import AnabelianGeometry.ProPGrothendieckConjecture.CuspidalExtensions.Statements.TrivialActions
import AnabelianGeometry.ProPGrothendieckConjecture.CuspidalExtensions.CuspidalInertia.FilledGroup

noncomputable section
namespace ProPGrothendieck.CuspidalExtension
open Multiplicative NumberField ProPGrothendieck.MeasureValuedCocycles
variable {p : ℕ} [Fact p.Prime] {g n : ℕ} {B F E B' P E' P' : Type} [Group B] [TopologicalSpace B] [Group F] [TopologicalSpace F]
  [Group E] [TopologicalSpace E] [Group B'] [TopologicalSpace B'] [Group P] [TopologicalSpace P] [Group E'] [TopologicalSpace E']
  [Group P'] [TopologicalSpace P'] {χ : B →* ℤ_[p]ˣ} {M : Mx χ g n F E} {r : B' →* E}
theorem exists_continuous_monoidHom_lift_of_surjective {G H K : Type} [Group G] [TopologicalSpace G] [CompactSpace G] [Group H] [TopologicalSpace H] [T2Space H] [Group K] [TopologicalSpace K]
    (π : G →* H) (hc : Continuous π) (hs : Function.Surjective π) (l : G →* K) (hl : Continuous l) (hk : ∀ x, π x = 1 → l x = 1) :
    ∃ l' : H →* K, Continuous l' ∧ ∀ x, l' (π x) = l x := by
  let l' := π.liftOfSurjective hs ⟨l, hk⟩
  have h : ∀ x, l' (π x) = l x := fun x => π.liftOfRightInverse_comp_apply _ _ _ x
  refine ⟨l', ?_, h⟩
  rw [(hc.isClosedMap.isQuotientMap hc hs).continuous_iff]
  rwa [show l' ∘ π = l from funext h]
end ProPGrothendieck.CuspidalExtension
