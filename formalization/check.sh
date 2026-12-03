#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
printf '%s  ../main.pdf\n' bd7d4b4a3bf54492f9f9df5892fc50df8efae358aec42af26a6bedaad3122adb | sha256sum -c --quiet
[[ $(lean --githash) == 611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9 ]]
bash prepare.sh
if [[ ! -f .lake/packages/mathlib/.lake/build/lib/lean/Mathlib.olean ]]; then
  MATHLIB_CACHE_DIR="$PWD/.lake/mathlib-cache" lake exe cache get Mathlib
fi
python3 - <<'PY'
import json
import subprocess
from pathlib import Path
for entry in json.loads(Path("lake-manifest.json").read_text())["packages"]:
    if entry["type"] == "git":
        name, rev = entry["name"], entry["rev"]
        actual = subprocess.check_output(["git", "-C", f".lake/packages/{name}", "rev-parse", "HEAD"], text=True).strip()
        if actual != rev:
            raise SystemExit(f"Unexpected Git revision for {name}")
PY
lake build ClassicalLienard
lake env lean -DwarningAsError=true Audit.lean
lake env bash -euc '
  export LEAN_NUM_THREADS=1
  while IFS= read -r -d "" source; do
    module=${source%.lean}
    leanchecker --verbose "${module//\//.}"
  done < <(find ClassicalLienard -type f -name "*.lean" -print0 | LC_ALL=C sort -z)
  lean -DwarningAsError=true ClassicalLienard.lean
'
