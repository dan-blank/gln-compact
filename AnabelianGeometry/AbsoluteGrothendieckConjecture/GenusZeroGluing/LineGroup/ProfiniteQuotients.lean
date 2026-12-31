import AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusZeroGluing.IntermediateStatements
import Mathlib.Topology.Algebra.ClopenNhdofOne

namespace AbsoluteGrothendieck.GenusZeroProLGluing
open AbsoluteGrothendieck.SecondMomentDistributions (ProP FreeSys)
noncomputable section
set_option autoImplicit false
variable (l : ℕ) [Fact l.Prime]

theorem ge_fac {G F₀ F : Type} [Group G] [TopologicalSpace G] [CompactSpace G] [Group F₀] [TopologicalSpace F₀]
    [T2Space F₀] [Group F] [TopologicalSpace F] (π₀ : G →* F₀) (π : G →* F) (h0 : Continuous π₀)
    (hs : Function.Surjective π₀) (hc : Continuous π) (hk : π₀.ker ≤ π.ker) :
    ∃ q : F₀ →* F, Continuous q ∧ ∀ g : G, q (π₀ g) = π g := by
  let q := π₀.liftOfSurjective hs ⟨π, hk⟩
  have hq : ∀ g : G, q (π₀ g) = π g := fun g =>
    MonoidHom.liftOfRightInverse_comp_apply π₀ _ (Function.rightInverse_surjInv hs) ⟨π, hk⟩ g
  refine ⟨q, ?_, hq⟩
  have hQ : Topology.IsQuotientMap π₀ := (h0.isClosedMap).isQuotientMap h0 hs
  rw [hQ.continuous_iff]
  have : (q ∘ π₀) = π := funext hq
  rw [this]; exact hc

end
end AbsoluteGrothendieck.GenusZeroProLGluing
