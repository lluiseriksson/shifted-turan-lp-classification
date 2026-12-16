import Lake
open Lake DSL

package «shifted-turan-lp» where
  moreLeanArgs := #["-DwarningAsError=true"]

@[default_target]
lean_lib ShiftedTuranLP where
  roots := #[`ShiftedTuranLP]
