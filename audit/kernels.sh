#!/bin/bash
set -euo pipefail
dst=$1
root=$PWD
python3 -IB audit/guard.py kernels .
cp -R lean "$dst/lean"
chmod -R u+w "$dst/lean"
cd "$dst/lean"
lake --wfail build
lake env leanchecker --fresh Gsvm2rl
cat > AllAxioms.lean << 'LEAN_EOF'
import Lean
import Gsvm2rl

open Lean in
#eval show CoreM Unit from do
  let env ← getEnv
  let some modIdx := env.getModuleIdx? `Gsvm2rl
    | throwError "module Gsvm2rl not found"
  let mut names : Array Name := #[]
  for (n, _) in env.constants.map₁.toList do
    if env.getModuleIdxFor? n == some modIdx then
      names := names.push n
  names := names.qsort (fun a b => a.toString < b.toString)
  for n in names do
    let axs ← collectAxioms n
    let axList := axs.toList.mergeSort (fun a b => a.toString < b.toString)
    IO.println s!"{n}\t{",".intercalate (axList.map Name.toString)}"
LEAN_EOF
lake env lean -DwarningAsError=true AllAxioms.lean >all_axioms.tsv
{ echo 'import Gsvm2rl'; awk '/^(theorem|def|structure|inductive) / {print "#print axioms Gsvm2rl."$2}' Gsvm2rl.lean; } >Axioms.lean
lake env lean -DwarningAsError=true Axioms.lean >axioms
lake env leanexport Gsvm2rl -- $(awk '/^theorem / {print "Gsvm2rl."$2}' Gsvm2rl.lean) >core.ndjson
python3 -IB "$root/audit/guard.py" export . "$root"
nanoda_bin nanoda.json >nano.log
tail -1 nano.log
con-ron --verified --jobs="${LEAN_NUM_THREADS:-2}" core.ndjson
