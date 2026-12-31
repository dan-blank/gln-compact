import Mathlib
import AnabelianGeometry.Foundations.Curves.CorrespondenceAdditivity.AdelesStatement
import AnabelianGeometry.Foundations.Curves.ResiduePairingSpecialization.AdmissibleFunctionExistence
import AnabelianGeometry.Foundations.Curves.GenericValues.Main

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

def RationalDivisorsAdd : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ C : Cv K Ω, C.IsCurveModel →
  ∀ (L : IntermediateField K Ω) (X X' : C.Dv), X ∈ RationallySpannedDivisors C L → X' ∈ RationallySpannedDivisors C L → X + X' ∈ RationallySpannedDivisors C L

theorem adelePairing_add_right {p : ℕ} {K k Ω : Type} [Field K] [Field k] [Field Ω] [Algebra K k]
    [Algebra k Ω] [Algebra K Ω] [IsScalarTower K k Ω] (hp : p.Prime) (hU : IsUniversalDomain p K k Ω)
    {C : Cv K Ω} (hC : C.IsCurveModel) (Δ : CoordinateDerivation₂ C) (ξ : C.CurvePlace₂ →₀ C.F) (h h' : C.F) :
    Δ.pr ξ (h + h') = Δ.pr ξ h + Δ.pr ξ h' := by
  unfold CoordinateDerivation₂.pr Finsupp.sum
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun V _ => ?_
  simp only [mul_add, residue_add₂ hp hU hC Δ]

end PadicSections.G.Mv
