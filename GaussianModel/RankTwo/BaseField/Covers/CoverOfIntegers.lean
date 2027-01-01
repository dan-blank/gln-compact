import GaussianModel.RankTwo.Lattices.RayClasses
import GaussianModel.RankTwo.BaseField.Windows
import GaussianModel.RankTwo.BaseField.RayClass.LargerCovers

noncomputable section
namespace RankTwoForms
open GaussianFoundations GaussianFoundations.Integers Lin.Sub Filter Topology Galois Set
open Maass.Legs (covers Restricts exists_restricts eventually_le_covers)
variable {L : Lin} [World L] {ι : Type} [Finite ι] {Z Z' : Flow} {X : L.Sub ι} 

theorem exists_subgroup [HasCopies L] {K F Ω : SubField L} {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    (E : GalExt K Ω G) (c : constants L ≤ K) (l : K ≤ F) (k : F ≤ Ω) : ∃ (H : Subgroup G) (_ : CompactSpace H) (E' : GalExt F Ω H),
      (∀ g, E' g = E g) ∧ ∀ g, (∀ (ι : Type) [Finite ι] (X : L.Sub ι), F X → E g X = X) → g ∈ H := by
  let H : Subgroup G := ⟨⟨⟨{g | ∀ (ι : Type) [Finite ι] (X : L.Sub ι), F X → E g X = X}, fun a b ι _ X m => by rw [E.mul_apply _ _ (k m), a ι X m, b ι X m]⟩,
    fun _ _ _ m => E.one_apply (k m)⟩, fun {g} a ι _ X m => by simpa [E.one_apply (k m), a ι X m] using (E.mul_apply g g⁻¹ (k m)).symm⟩
  have : IsClosed (H : Set G) := by
    change IsClosed {g | ∀ (ι : Type) [Finite ι] (X : L.Sub ι), F X → E g X = X}
    simp only [ofPred_forall]
    exact isClosed_iInter fun _ => isClosed_iInter fun _ => isClosed_biInter fun _ m => isClosed_eq (E.continuous (k m)) continuous_const
  exact ⟨H, isCompact_iff_compactSpace.1 this.isCompact, { subExt E H with
    fixed_iff := ⟨fun m => ⟨k m, fun g => g.2 _ _ m⟩, fun h => (facts E c).intermediate l k h.1 fun g m => h.2 ⟨g, m⟩⟩ }, fun _ => rfl, fun _ => id⟩

end RankTwoForms
