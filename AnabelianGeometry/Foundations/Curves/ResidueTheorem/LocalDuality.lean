import Mathlib
import AnabelianGeometry.Foundations.Curves.ResidueTheorem.ResidueNondegenerate

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

theorem residue_at_place_zero {p : ℕ} {K k Ω : Type} [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω]
    [Algebra K Ω] [IsScalarTower K k Ω] (hp : p.Prime) (hU : IsUniversalDomain p K k Ω) {C : Cv K Ω} (hC : C.IsCurveModel)
    (Δ : CoordinateDerivation₂ C) (V : C.CurvePlace₂) : Δ.rs V 0 = 0 := by
  have := residue_smul_add hp hU hC Δ V 1 0 0
  rw [one_smul, add_zero, one_mul] at this
  exact left_eq_add.1 this

end PadicSections.G.Mv
