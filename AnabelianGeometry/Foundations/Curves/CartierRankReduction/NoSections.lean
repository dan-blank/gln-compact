import Mathlib
import AnabelianGeometry.Foundations.Curves.CartierRankReduction.DegreeZero
import AnabelianGeometry.Foundations.Curves.CartierRankReduction.CanonicalDivisor
import AnabelianGeometry.Foundations.Curves.RegularDifferentials.CanonicalDimension
import AnabelianGeometry.Foundations.Curves.ResidueTheorem.CanonicalDegree
import AnabelianGeometry.Foundations.Curves.DifferentialForms.SimplePole
import AnabelianGeometry.Foundations.Assembly.ThetaFunctions.Jacobian

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

theorem riemannRochDim_le_sub_point_add_one {p : ℕ} {K k Ω : Type} [Field K] [Field k] [Field Ω] [Algebra K k]
    [Algebra k Ω] [Algebra K Ω] [IsScalarTower K k Ω] (hU : IsUniversalDomain p K k Ω) {C : Cv K Ω} (hC : C.IsCurveModel)
    (Δ : CoordinateDerivation₂ C) (D : C.Dv) (V : C.CurvePlace₂) : C.ℓ D ≤ C.ℓ (D - C.pnt V) + 1 := by
  obtain ⟨hRR, -⟩ := riemannRoch_and_deg_canonical hU hC Δ
  have h1 := hRR D
  have h2 := hRR (D - C.pnt V)
  have hd : B.HDiv.deg (D - C.pnt V) = B.HDiv.deg D - 1 := by
    rw [PadicSections.G.Mv.PointDivisorDegreeEll.deg_sub, PadicSections.G.Mv.PointDivisorDegreeEll.deg_pointDivisor hU hC]
  have he : Δ.K₀ - (D - C.pnt V) = (Δ.K₀ - D) + C.pnt V := by abel
  have hle : Δ.K₀ - D ≤ Δ.K₀ - (D - C.pnt V) := by
    rw [he]
    exact le_add_of_nonneg_right (Finsupp.single_nonneg.2 zero_le_one)
  have hfd := (hC.2.1.1 (Δ.K₀ - (D - C.pnt V))).1
  have hm : C.ℓ (Δ.K₀ - D) ≤ C.ℓ (Δ.K₀ - (D - C.pnt V)) :=
    Submodule.finrank_mono (PadicSections.G.riemannRochSpace_mono₄ hle)
  omega

end PadicSections.G.Mv
