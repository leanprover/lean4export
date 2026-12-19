import Lean

/-!
Lets the exporter build on toolchains both before and after Lean v4.38.0, which added byte array
literals (`Lean.Literal.byteArrayVal`) and replaced `Lean.InductiveVal.isReflexive` by the
inductive flags of the kernel renovation. lean-action and other tools build this repository's
`HEAD` with their own `lean-toolchain`, so it has to build on both.
-/

open Lean Elab Command

/--
`if_const c then cmd₁ else cmd₂` elaborates `cmd₁` if the constant `c` exists and `cmd₂`
otherwise. Both commands are parsed, but only one is elaborated.
-/
syntax (name := ifConst) "if_const " ident " then " command " else " command : command

@[command_elab ifConst] def elabIfConst : CommandElab
  | `(if_const $c:ident then $t:command else $e:command) => do
    if (← getEnv).contains c.getId then elabCommand t else elabCommand e
  | _ => throwUnsupportedSyntax
