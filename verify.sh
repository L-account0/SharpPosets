#!/usr/bin/env bash
# Run in the repository root on Linux with bubblewrap and user namespaces.
set -euo pipefail
prefix=$(lean --print-prefix)
for binary in leanexport leanchecker nanoda_bin con-ron; do
  test -x "$prefix/bin/$binary" || { echo "Missing $binary" >&2; exit 1; }
done
lake exe cache get $(awk '/^public import Mathlib/ {print $3}' *.lean | sort -u)
lake build SharpChecks
python3 - "$prefix" <<'PY'
import json, pathlib, subprocess, sys, tempfile
bin_dir = pathlib.Path(sys.argv[1]) / "bin"
config = json.loads(pathlib.Path("comparator.json").read_text())
config.pop("enable_nanoda", None)
config["external_kernels"] = {name: [str(bin_dir / binary)] for name,binary in
                              [("nanoda","nanoda_bin"),("con-ron","con-ron")]}
with tempfile.TemporaryDirectory() as tmp:
    path = pathlib.Path(tmp) / "verify.json"
    path.write_text(json.dumps(config))
    subprocess.run(["lake","comparator","--config",str(path)],check=True)
PY
