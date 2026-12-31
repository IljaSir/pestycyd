"""Rewrite format 3.1 exports as format 3.2.0 (Lean 4.38).

    python tools/upgrade_corpus.py --official .../bin/leanchecker OUT FILE...

Format 3.2.0 drops ``isReflexive`` and adds five flags per inductive type,
which the official kernel checks.  Four follow from the block; whether a
proposition is impredicative needs the sorts of its fields, so both values
are tried and the official kernel picks.  Only files that it accepts are
written: Lean 4.38 also changed which recursors exist (``Acc`` no longer
eliminates into ``Type``), and an export that depends on that has no
counterpart.
"""

from __future__ import annotations

import argparse
import copy
import json
import re
import subprocess
import sys
import tempfile
from pathlib import Path


def level_kind(levels: dict[int, dict], level: int) -> str:
    """``zero`` (always), ``positive`` (never zero) or ``depends``."""
    if level == 0:
        return "zero"
    record = levels[level]
    if "succ" in record:
        return "positive"
    if "param" in record:
        return "depends"
    if "max" in record:
        kinds = [level_kind(levels, item) for item in record["max"]]
        return "positive" if "positive" in kinds else "zero" if set(kinds) == {"zero"} else "depends"
    return level_kind(levels, record["imax"][1])


def mentions(exprs: dict[int, dict], root: int, names: set[int]) -> bool:
    todo, seen = [root], set()
    while todo:
        number = todo.pop()
        if number in seen:
            continue
        seen.add(number)
        record = exprs[number]
        if "const" in record and record["const"]["name"] in names:
            return True
        for key, value in record.items():
            if isinstance(value, dict):
                todo += [value[field] for field in ("fn", "arg", "type", "body", "value", "struct", "expr") if field in value]
    return False


def upgrade_block(block: dict, levels: dict[int, dict], exprs: dict[int, dict], impredicative: bool) -> None:
    types, ctors = block["types"], {ctor["name"]: ctor for ctor in block["ctors"]}
    names = {item["name"] for item in types}
    result = types[0]["type"]
    while "forallE" in exprs[result]:
        result = exprs[result]["forallE"]["body"]
    kind = level_kind(levels, exprs[result]["sort"]) if "sort" in exprs[result] else "depends"
    if impredicative:  # their recursors no longer reduce
        for recursor in block["recs"]:
            recursor["rules"] = []
    for item in types:
        item.pop("isReflexive", None)
        own = [ctors[name] for name in item["ctors"]]
        single = len(types) == 1 and len(own) == 1 and not impredicative
        k = single and kind == "zero" and own[0]["numFields"] == 0
        projections = len(own) == 1 and not impredicative and item["numIndices"] == 0
        eta = single and projections
        if eta:
            ctor_type = own[0]["type"]
            for position in range(own[0]["numParams"] + own[0]["numFields"]):
                if "forallE" not in exprs[ctor_type]:
                    break
                binder = exprs[ctor_type]["forallE"]
                if position >= own[0]["numParams"] and mentions(exprs, binder["type"], names):
                    eta = False
                ctor_type = binder["body"]
        large = kind == "positive" or (len(types) == 1 and not impredicative and (not own or eta or k))
        item.update(isImpredicative=impredicative, isK=k, hasProjections=projections, hasEta=eta, hasLargeElim=large)


def accepted(official: str, lines: list[dict]) -> str | None:
    """``None`` if the official kernel accepts, else its last line."""
    with tempfile.NamedTemporaryFile("w", suffix=".ndjson") as file:
        file.write("".join(json.dumps(line, separators=(",", ":"), ensure_ascii=False) + "\n" for line in lines))
        file.flush()
        run = subprocess.run([official, "--from-export", file.name], capture_output=True, text=True, timeout=120)
    return None if run.returncode == 0 else ((run.stdout + run.stderr).strip().splitlines() or ["no output"])[0]


def upgrade(lines: list[dict], official: str, lean: str) -> tuple[list[dict], str | None]:
    lines = copy.deepcopy(lines)
    if "meta" in lines[0]:
        # Checkers may refuse a file by the Lean version it names.
        lines[0]["meta"]["format"]["version"] = "3.2.0"
        lines[0]["meta"]["lean"] = {"githash": "pestycyd-upgraded", "version": lean}
    levels = {line["il"]: line for line in lines if "il" in line}
    exprs = {line["ie"]: line for line in lines if "ie" in line}
    for index, line in enumerate(lines):
        if "inductive" not in line:
            continue
        original, reason = line["inductive"], None
        for impredicative in (False, True):
            line["inductive"] = copy.deepcopy(original)
            upgrade_block(line["inductive"], levels, exprs, impredicative)
            reason = accepted(official, lines[: index + 1])
            if reason is None:
                break
        if reason is not None:
            return lines, f"line {index + 1}: {reason}"
    return lines, accepted(official, lines)


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("--official", required=True, help="leanchecker of Lean 4.38 or later, next to its lean")
    parser.add_argument("out", type=Path)
    parser.add_argument("files", nargs="+", type=Path)
    args = parser.parse_args()
    text = subprocess.run([str(Path(args.official).with_name("lean")), "--version"],
                          capture_output=True, text=True, check=True).stdout
    lean = re.search(r"version ([^,\s]+)", text)[1]
    args.out.mkdir(parents=True, exist_ok=True)
    failed = 0
    for file in args.files:
        lines = [json.loads(line) for line in file.read_text().splitlines() if line.strip()]
        upgraded, reason = upgrade(lines, args.official, lean)
        if reason is None:
            (args.out / file.name).write_text("".join(
                json.dumps(line, separators=(",", ":"), ensure_ascii=False) + "\n" for line in upgraded))
        failed += reason is not None
        print(f"{'ok  ' if reason is None else 'DROP'} {file.name}{'' if reason is None else ': ' + reason[:160]}", flush=True)
    print(f"{len(args.files) - failed} upgraded, {failed} dropped")
    return 0


if __name__ == "__main__":
    sys.exit(main())
