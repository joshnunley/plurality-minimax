#!/bin/bash
set -euo pipefail
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
for f in field_caps field_anchor
do
  g++ -std=c++20 -O3 -DMARGIN "$f.cpp" -o "$tmp/$f"
  "$tmp/$f"
done
python3 tie_bounds.py
