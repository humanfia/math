import Lake

open Lake DSL

package «crouzeix-conjecture»

require "leanprover-community" / mathlib from git "https://github.com/leanprover-community/mathlib4" @ "v4.36.0"

@[default_target]
lean_lib CrouzeixConjecture

@[default_script]
script verify do
  let child ← IO.Process.spawn {
    cmd := "sh"
    args := #["verify.sh"]
    stdin := .inherit
    stdout := .inherit
    stderr := .inherit
  }
  child.wait
