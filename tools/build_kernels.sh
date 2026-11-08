#!/bin/bash
# Build the Lean Kernel Arena checkers from upstream HEAD into $KERNELS
# (default ~/.local/share/pestycyd/kernels). Plain release builds: the
# Arena's PGO steps are skipped, so timings differ but verdicts do not.
# Revisions land in $KERNELS/REVS; per-chain logs in $KERNELS/*.log.
# official, paranoid and lean4lean come from the elan Lean toolchain.
#
# Needs cargo, elan/lake, git; tenet installs a user-local .NET 10 SDK
# into ~/.dotnet when none is there.
set -u
K=${KERNELS:-$HOME/.local/share/pestycyd/kernels}
mkdir -p "$K" && cd "$K" || exit 1
: > REVS

clone() { # dir url branch
  if [ -d "$1/.git" ]; then
    git -C "$1" fetch -q origin "$3" && git -C "$1" checkout -q FETCH_HEAD
  else
    git clone -q -b "$3" "$2" "$1"
  fi
  echo "$1 $(git -C "$1" rev-parse --short=9 HEAD)" >> REVS
}
step() { echo "=== $1 $(date +%T)"; }
report() { if [ "$2" -eq 0 ]; then echo "OK $1"; else echo "FAIL $1"; fi; }

cargo_chain() {
  step logos
  clone logos-kernel https://github.com/Brahmastra-Labs/logicaffeine main
  (cd logos-kernel && cargo build --locked --profile arena -p logicaffeine-kernel \
     --features unchecked-access --example logos_kernel)
  report logos $?
  for spec in nanoda:ammkrn/nanoda_lib:master nanobruijn:nomeata/nanobruijn:master \
              nanoclo:sgraf812/nanoclo:main sokonanoda:intgrah/sokonanoda:master \
              kefir:dmitrykorolev/kefir:main con-ron:leanprover/con-ron:master \
              nano-lean:sdiehl/nano-lean:main; do
    IFS=: read -r n r b <<< "$spec"
    step "$n"; clone "$n" "https://github.com/$r" "$b"
    (cd "$n" && cargo build --release); report "$n" $?
  done
  # Aver interprets Pestka's sources (pestka-vm) and compiles them (pestka).
  step aver; clone aver-src https://github.com/jasisz/aver main
  (cd aver-src && cargo build --release --bin aver); report aver $?
}

lean_chain() {
  step con-leche; clone con-leche https://github.com/leanprover/con-leche master
  (cd con-leche && lake build con-leche); report con-leche $?
}

tenet_chain() {
  step tenet; clone tenet https://github.com/keithadler/tenet main
  dotnet=$(command -v dotnet || echo "$HOME/.dotnet/dotnet")
  if [ ! -x "$dotnet" ]; then
    curl -sSL https://dot.net/v1/dotnet-install.sh -o "$K/dotnet-install.sh" &&
      bash "$K/dotnet-install.sh" --channel 10.0 --install-dir "$HOME/.dotnet" >/dev/null
    dotnet=$HOME/.dotnet/dotnet
  fi
  case "$(uname -s)-$(uname -m)" in
    Darwin-arm64) rid=osx-arm64 ;; Darwin-x86_64) rid=osx-x64 ;;
    Linux-aarch64) rid=linux-arm64 ;; *) rid=linux-x64 ;;
  esac
  (cd tenet && "$dotnet" publish src/Tenet.Cli -c Release -f net10.0 \
     -p:TargetFrameworks=net10.0 --self-contained true -r "$rid" -o arena-bin)
  report tenet $?
}

cargo_chain > cargo.log 2>&1 &
lean_chain > lean.log 2>&1 &
tenet_chain > tenet.log 2>&1 &
wait
grep -hE "^(OK|FAIL)" cargo.log lean.log tenet.log
cat REVS
