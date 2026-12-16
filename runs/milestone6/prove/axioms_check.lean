import CakeML
open Lean Elab Command
#eval show CommandElabM Unit from do
  let env ← getEnv
  let pre := #["CakeML.Basis.", "CakeML.Characteristic.CfDiv", "CakeML.Characteristic.CfLetAuto", "CakeML.Characteristic.CfMain",
    "CakeML.Translator.Monadic.", "CakeML.Translator.StdPrelude", "CakeML.Aux.M6", "CakeML.Prelude.BalancedMap", "CakeML.Prelude.BasisOperations", "CakeML.Prelude.BasisSizes", "CakeML.Prelude.ConcatWords", "CakeML.Prelude.LazyAppend", "CakeML.Prelude.RatBasis"]
  let mut n := 0
  let mut ax : NameSet := {}
  for (c, ci) in env.constants.toList do
    match ci with
    | .thmInfo _ =>
      match env.getModuleIdxFor? c with
      | some i =>
        let m := (env.header.moduleNames[i.toNat]!).toString
        if pre.any (fun p => m.startsWith p) then
          n := n + 1
          let a ← liftCoreM (Lean.collectAxioms c)
          for x in a do ax := ax.insert x
      | none => pure ()
    | _ => pure ()
  IO.println s!"M6-module theorems: {n}; axioms used: {ax.toList}"
