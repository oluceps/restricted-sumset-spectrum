#!/usr/bin/env bash
set -euo pipefail

cd "$(dirname "$0")/.."
imports=$(grep -rhoE 'Mathlib\.[A-Za-z0-9_.]+' --include='*.lean' ./*.lean RestrictedSums | sort -u)
mapfile -t modules <<< "$imports"
lake exe cache get "${modules[@]}"
