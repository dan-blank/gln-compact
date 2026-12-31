import Mathlib
import AnabelianGeometry.Foundations.Curves.ExactForms.VanishingReduction
import AnabelianGeometry.Foundations.Curves.HurwitzInequality.Orders

noncomputable section

open Classical

namespace PadicSections.G

open PadicSections.G.ThetaVarieties PadicSections.G.Mv

def ExactFormPrimitiveBound : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ C : Cv K Ω, C.IsCurveModel → ∀ Δ : CoordinateDerivation₂ C,
  ∀ Q, IsNonspecialPointFamily C (k0 K k Ω) Q → ∀ f : C.F, Δ.dr f ∈ Δ.FormsWithBoundedPoles (p • C.PlaceSumDivisor₂ Q) →
    ∃ h ∈ B.LSp (p • C.PlaceSumDivisor₂ Q), Δ.dr h = Δ.dr f

theorem sumOfPoints_nonneg {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] (C : Cv K Ω)
    (P : Fin C.g → C.CurvePlace₂) : 0 ≤ C.PlaceSumDivisor₂ P := by
  unfold Cv.PlaceSumDivisor₂
  exact Finset.sum_nonneg fun j _ => by
    intro V
    rw [Finsupp.single_apply]
    split_ifs <;> simp

end PadicSections.G
