import GaussianModel.Cohomology.Family.Smooth.TwoDegreeRanks
import GaussianModel.Cohomology.GenericBundles.RationalBundles
import GaussianModel.Cohomology.GenericBundles.Sheaf.Main
import GaussianModel.Cohomology.Classes.Product.SiteIndependence

set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace GaussianCohomology.Family.Smooth
open Filter Function CategoryTheory Limits RamanujanBound RamanujanBound.Axes GaussianCohomology.Angles GaussianCohomology.Angles.Sheaf FormsAsCovers.Hall.Angles.Free FormsAsCovers.Hall.Angles.OnLines Real
open GaussianFoundations (Site)
open GaussianFoundations.Laurent (OpField Lies lying)
variable {R : Type} [OpField R] {r : ℕ} [NeZero r] {s : Scale r}

variable (R s) in
abbrev central := ((s.lines R).rankFn 0).comap (FinPart.map (up r R))

theorem exists_further {S T : Set Site} (c : T.Countable) (l : S ⊆ T) : ∃ e : Site ↪ Site, (∀ x : R, Lies S x → copyAlong e x = x) ∧
    (lying R Sᶜ).map (copyAlong e) = lying R Tᶜ := by
  obtain ⟨u, a⟩ := Exact.exists_onto_compl (c.mono l)
  obtain ⟨v, b⟩ := Exact.exists_onto_compl c
  have fix x (m : x ∈ S) : extend u v id x = x := extend_apply' _ _ _ fun h => a.le h m
  have move := u.injective.extend_apply v id
  have split x : x ∈ S ∨ x ∈ Set.range u := a ▸ em _
  have off x : v x ∉ S := fun m => b.le ⟨x, rfl⟩ (l m)
  refine ⟨⟨extend u v id, fun x y e => ?_⟩, fun x h => (copyAlong_eq (g := 1) h fun x m => by exact (fix x m).symm).trans (one_smul ..), ?_⟩
  · have := v.injective; rcases split x with p | ⟨x, rfl⟩ <;> rcases split y with q | ⟨y, rfl⟩ <;> grind
  rw [← a, ← b, ← Exact.range_copy, ← Exact.range_copy, RingHom.map_range]
  exact congrArg _ (RingHom.ext fun x => (ClassSpace.copyAlong_twice ..).trans (congrArg (copyAlong · x) (Embedding.ext move)))

variable [IsHard (GaussianFoundations.Laurent.lin R)]

end GaussianCohomology.Family.Smooth
