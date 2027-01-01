import AnabelianGeometry.AbsoluteGrothendieckConjecture.NonsplitCompleteCurves.LocalSection.CrossedProductOfSetSection
import AnabelianGeometry.AbsoluteGrothendieckConjecture.NonsplitLocalTheorem.ProfiniteSections.Main
import AnabelianGeometry.AbsoluteGrothendieckConjecture.NonsplitLocalTheorem.CrossedProduct.SetSection

namespace AbsoluteGrothendieck.SurfaceGroupCrossedProduct.Lc
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorClosedSurface AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ClosedSurfaceGroups AbsoluteGrothendieck.CrossedProductExtension.CuspidalSection AbsoluteGrothendieck.CrossedProductExtension.FactorSystem
open AbsoluteGrothendieck.CrossedProductExtension (KernelHomologyHodgeTateZeroOne)
noncomputable section
variable (p : ℕ) [Fact p.Prime]

section
variable {Γ : Subgroup (padicAbsGaloisGroup p)} {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
  [CompactSpace E] [T2Space E] [TotallyDisconnectedSpace E]

theorem lc_sec (π : E →* Γ) (hΓ : IsOpen (Γ : Set (padicAbsGaloisGroup p))) (hπ : Continuous π)
    (hsurj : Function.Surjective π) (G3 : Subgroup (padicAbsGaloisGroup p)) (hG3 : IsOpen (G3 : Set (padicAbsGaloisGroup p)))
    (h3 : G3 ≤ Γ) (s0 : InertiaOfOpenSubgroup p G3 →* E) (hs0c : Continuous s0)
    (hs0 : ∀ σ : InertiaOfOpenSubgroup p G3, ((π (s0 σ) : Γ) : padicAbsGaloisGroup p) = ((σ : padicInertiaSubgroup p) : padicAbsGaloisGroup p)) :
    ∃ s : Γ → E, Continuous s ∧ (∀ σ : Γ, π (s σ) = σ) ∧ ∀ (σ : G3) (hσ : (σ : padicAbsGaloisGroup p) ∈ padicInertiaSubgroup p),
      s (Subgroup.inclusion h3 σ) = s0 ⟨⟨σ, hσ⟩, σ.2⟩ := by
  have := compactSpace_open_padicGalois_subgroup p Γ hΓ
  let C : Set Γ := {σ | (σ : padicAbsGaloisGroup p) ∈ G3 ∧ (σ : padicAbsGaloisGroup p) ∈ padicInertiaSubgroup p}
  have hC : IsClosed C :=
    ((Subgroup.isClosed_of_isOpen G3 hG3).inter (padicInertiaSubgroup_closed p)).preimage continuous_subtype_val
  let j : C → InertiaOfOpenSubgroup p G3 := fun c => ⟨⟨((c : Γ) : padicAbsGaloisGroup p), c.2.2⟩, c.2.1⟩
  have hj : Continuous j := Continuous.subtype_mk (Continuous.subtype_mk
    (continuous_subtype_val.comp continuous_subtype_val) _) _
  obtain ⟨s, h1, h2, h4⟩ := AbsoluteGrothendieck.CrossedProductExtension.ProfiniteSections.profinite_surjection_section E Γ π C (fun c => s0 (j c)) hπ hsurj hC (hs0c.comp hj)
    (fun c => Subtype.ext (hs0 (j c)))
  exact ⟨s, h1, h2, fun σ hσ => h4 ⟨Subgroup.inclusion h3 σ, σ.2, hσ⟩⟩

end

end
end AbsoluteGrothendieck.SurfaceGroupCrossedProduct.Lc
