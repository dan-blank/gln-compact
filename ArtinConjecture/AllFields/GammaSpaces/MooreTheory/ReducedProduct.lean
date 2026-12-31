import ArtinConjecture.AllFields.GammaSpaces.StableHomology.Properties
set_option backward.isDefEq.respectTransparency false
open CategoryTheory Limits Opposite Function
noncomputable section
namespace ArtinAllFields.GammaSpaceModel.Moore
variable {R : Type} [CommRing R] {J : Type} (l : Filter J) (X : J → GSp) (o : ∀ j n K, ((X j).obj n).obj K)

structure Large where
  s : Set J
  mem : s ∈ l

instance : Preorder (Large l) := .lift fun s => OrderDual.toDual s.s
instance : Nonempty (Large l) := ⟨⟨_, l.univ_mem⟩⟩
instance : IsDirectedOrder (Large l) := ⟨fun s t => ⟨⟨_, l.inter_mem s.2 t.2⟩, fun _ => And.left, fun _ => And.right⟩⟩

end ArtinAllFields.GammaSpaceModel.Moore
