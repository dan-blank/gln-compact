import GaussianModel.QuaternionForms.ModularCurves.CuspForms.AtkinLehnerCosets

namespace QuaternionForms.Modular
open CongruenceSubgroup Forms
open scoped MatrixGroups

variable {N q : ℕ} {t : Gamma0 N → Option (Fin q) → Gamma0 N} {φ : Gamma0 N → ℤ}

namespace Forms

theorem atkinLehner_one_coe_gamma0 (γ : Gamma0 N) : IsAtkinLehnerMatrix N 1 γ.1.1 := .of_det γ.1.2 ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 (Gamma0_mem.1 γ.2))

def size (A : Mat) : ℤ := A 0 0 ^ 2 + A 0 1 ^ 2 + A 1 0 ^ 2 + A 1 1 ^ 2

end Forms

end QuaternionForms.Modular
