#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
lean --version
lake exe cache get
lake build
cfg=$(mktemp)
trap 'rm -f "$cfg"' EXIT
python3 - "$cfg" "$(lean --print-prefix)" <<'PY'
import json, pathlib, sys
d = json.loads(pathlib.Path("comparator.json").read_text())
assert "external_kernels" not in d
prefix = pathlib.Path(sys.argv[2]) / "bin"
d["external_kernels"] = {k: [str(prefix / v)] for k, v in
                        [("nanoda", "nanoda_bin"), ("con-ron", "con-ron")]}
pathlib.Path(sys.argv[1]).write_text(json.dumps(d))
PY
lake comparator --config "$cfg"
