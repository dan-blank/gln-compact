import AnabelianGeometry.Foundations.MagnusExpansion.NormalWordSpan

namespace PadicSections
namespace MagnusFiltration
namespace TruncatedWordAction

open Classical WordCoefficientFiltration FirstLetterOperator NilpotentLetterRelator NormalWordSpanning

variable {g : ℕ} (n p w : ℕ)

def WeightFiltrationStep : Submodule ℤ (FreeAlgebra ℤ (SL (g + 1))) where
  carrier := {c | HasCoeffWeightGe p w n c}
  add_mem' := fun ha hb => hasCoeffWeightGe_add ha hb
  zero_mem' := fun e => by rw [wordCoeff_zero₄]; exact dvd_zero _
  smul_mem' := fun r _ hc => hasCoeffWeightGe_smul r hc

theorem hJ (a : SL (g + 1)) : WeightFiltrationStep (g := g) n p w ≤ (WeightFiltrationStep n p w).comap (Lop g n a) :=
  fun _ hc => hasCoeffWeightGe_mono (Lop_raise g n p w n a hc) (Nat.le_add_right _ _)

noncomputable def Qop (a : SL (g + 1)) : Module.End ℤ (FreeAlgebra ℤ (SL (g + 1)) ⧸ WeightFiltrationStep (g := g) n p w) :=
  (WeightFiltrationStep n p w).mapQ (WeightFiltrationStep n p w) (Lop g n a) (hJ n p w a)

noncomputable def Phi : FreeAlgebra ℤ (SL (g + 1)) →ₐ[ℤ]
    Module.End ℤ (FreeAlgebra ℤ (SL (g + 1)) ⧸ WeightFiltrationStep (g := g) n p w) :=
  FreeAlgebra.lift ℤ (Qop n p w)

theorem inter (d : FreeAlgebra ℤ (SL (g + 1))) :
    ∀ c, Phi n p w d ((WeightFiltrationStep n p w).mkQ c) = (WeightFiltrationStep n p w).mkQ (phi g n d c) := by
  induction d using FreeAlgebra.induction with
  | grade0 r =>
    intro c
    rw [AlgHom.commutes, AlgHom.commutes, Module.algebraMap_end_apply,
      Module.algebraMap_end_apply, map_smul]
  | grade1 a =>
    intro c
    rw [Phi, FreeAlgebra.lift_ι_apply, phi_iota, Qop, Submodule.mkQ_apply, Submodule.mapQ_apply,
      Submodule.mkQ_apply]
  | mul x y hx hy => intro c; rw [map_mul, Module.End.mul_apply, hy, hx, map_mul, Module.End.mul_apply]
  | add x y hx hy => intro c; rw [map_add, LinearMap.add_apply, hx, hy, map_add, LinearMap.add_apply, map_add]

end TruncatedWordAction
end MagnusFiltration
end PadicSections
