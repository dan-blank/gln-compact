import Mathlib
import AnabelianGeometry.Foundations.AbelianVarieties.EquivariantJacobianMaps.MorphismSums

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

section T

variable {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω]

theorem quotientClass_sum {T : ThetaVarietyData k Ω} {ι : Type} (s : Finset ι) (f : ι → T.M) :
    ZarhinThetaJacobians.cl T (∑ g ∈ s, f g) = ∑ g ∈ s, ZarhinThetaJacobians.cl T (f g) :=
  map_sum (QuotientAddGroup.mk' T.Λ) f s

theorem mor_finset_sum {p h : ℕ} {T : ThetaVarietyData k Ω} (hT : T.IsThetaVariety p k h) {C : Cv k Ω} {ι : Type}
    (s : Finset ι) (ψ : ι → C.CurvePlace₂ → ZarhinThetaJacobians.ThetaQuotientGroup T) (hψ : ∀ g, Mor k C T (ψ g)) :
    Mor k C T (fun V => ∑ g ∈ s, ψ g V) := by
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact morphism_zero hT C
  | insert g s hg ih =>
    have e : (fun V => ∑ x ∈ insert g s, ψ x V) = ψ g + fun V => ∑ x ∈ s, ψ x V := by
      funext V; simp [Finset.sum_insert hg]
    rw [e]; exact MorphismAddition.mor_add hT (hψ g) ih

end T

end PadicSections.G.Mv
