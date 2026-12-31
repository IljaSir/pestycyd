#!/usr/bin/env -S uv run --script
# /// script
# requires-python = ">=3.11"
# dependencies = ["pyyaml"]
# ///
"""Write a Pestycyd config for the checkers of a Lean Kernel Arena checkout.

The Arena has a build and a run recipe for every checker. Build with its tool,
then turn the run recipes into a config:

    git clone https://github.com/leanprover/lean-kernel-arena && cd lean-kernel-arena
    uv run lka.py build-checker NAME        # or no name, for all of them
    uv run PESTYCYD/tools/arena_config.py . > PESTYCYD/pestycyd.arena.toml

Only checkers that work are written: each must accept a small valid export and
reject the same export with a wrong type. The others are listed on stderr. The
recipes are made for Linux; on macOS many of them do not build.

The recipes are other people's code. The Arena runs them in throwaway machines.
"""

import argparse
import json
import os
import re
import signal
import subprocess
import sys
import tempfile
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

import yaml

GOOD = Path(__file__).resolve().parent.parent / "corpus" / "lean-4.38" / "dependent-id.ndjson"
STATUS = {0: "accept", 1: "reject", 2: "decline"}  # the Arena's exit codes, and Pestycyd's


def with_wrong_type(text: str) -> str:
    """The export with its last definition's value replaced by its type."""
    lines = text.splitlines()
    for index in reversed(range(len(lines))):
        record = json.loads(lines[index])
        if "def" in record:
            record["def"]["value"] = record["def"]["type"]
            lines[index] = json.dumps(record, separators=(",", ":"))
            return "\n".join(lines) + "\n"
    raise ValueError("no definition")


def status(command: str, cwd: Path, file: Path) -> str:
    process = subprocess.Popen(
        ["sh", "-c", command], cwd=cwd, env={**os.environ, "IN": str(file)},
        stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL, start_new_session=True,
    )
    try:
        return STATUS.get(process.wait(timeout=60), f"exit code {process.returncode}")
    except subprocess.TimeoutExpired:
        os.killpg(process.pid, signal.SIGKILL)
        process.wait()
        return "timeout"


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    parser.add_argument("arena", type=Path, help="Arena checkout whose checkers are built")
    parser.add_argument("names", nargs="*", help="checkers to include (default: every built one)")
    parser.add_argument("--threads", type=int, help="threads per checker, instead of the recipe's")
    args = parser.parse_args()
    arena = args.arena.resolve()

    found = []
    for path in sorted((arena / "checkers").glob("*.yaml")):
        recipe = yaml.safe_load(path.read_text())
        cwd = arena / "_build" / "checkers" / path.stem
        if recipe.get("url") or recipe.get("dir"):
            cwd /= "src"
        if (args.names and path.stem not in args.names) or not cwd.is_dir():
            continue
        command = recipe["run"].strip()
        if args.threads and recipe.get("threads"):
            command = re.sub(rf"(?<![\w.]){recipe['threads']}(?![\w.])", str(args.threads), command)
        found.append((path.stem, command, cwd))
    for name in set(args.names) - {name for name, _, _ in found}:
        print(f"{name}: not built", file=sys.stderr)

    with tempfile.TemporaryDirectory() as directory:
        bad = Path(directory) / "wrong-type.ndjson"
        bad.write_text(with_wrong_type(GOOD.read_text()))
        with ThreadPoolExecutor(4) as pool:
            probes = list(pool.map(lambda c: (status(*c[1:], GOOD), status(*c[1:], bad)), found))

    print('version = 1\n\n[defaults]\ntimeout = 20.0\nstate = ".pestycyd"\n')
    print('[hunt]\nlenient-groups = [["con-leche", "con-ron"]]')
    for (name, command, cwd), probe in zip(found, probes):
        if probe != ("accept", "reject"):
            print(f"{name}: left out, valid file: {probe[0]}, invalid file: {probe[1]}", file=sys.stderr)
            continue
        # JSON strings are valid TOML basic strings.
        print(f"\n[kernels.{json.dumps(name)}]")
        print(f"command = {json.dumps(['sh', '-c', command])}")
        print(f"cwd = {json.dumps(str(cwd))}")
        print('env = { IN = "{file}" }\nverdict = "none"')
        print(f"{name}: ok", file=sys.stderr)
    return 0


if __name__ == "__main__":
    sys.exit(main())
