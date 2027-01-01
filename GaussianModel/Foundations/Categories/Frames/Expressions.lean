import GaussianModel.Foundations.Categories.Frames.WordSequences

noncomputable section
namespace GaussianFoundations.Cat.Frames
open CategoryTheory Limits MonoidalCategory Function Filter Statement Bridge Sorts
variable {κ ν : Type} [Finite κ] [Finite ν] {Z : Flow}

section
variable {S D : Type} [SmallCategory D] [Abelian D] [MonoidalCategory D] [SymmetricCategory D] [Numbers D] [Statement.Rules D] [SmallCategory S]
  [MonoidalCategory S] [SymmetricCategory S] [Preadditive S] [HasFiniteBiproducts S] {ι : S ⥤ D} [ι.Braided] [ι.Additive] [Sorted ι]
  {U V V' W : S} (A : Z → Subobject (ι.obj W)) {X : Z → SumSubobject (ι.obj V) κ}

def IsExpr (X : Z → SumSubobject (ι.obj V) κ) : Prop :=
  ∃ (U : S) (m : κ → (U ⟶ V)) (Y : _), Expression ι A Y ∧ ∀ u, X u = rep (fun i => ι.map (m i)) (Y u)

namespace IsExpr
variable {A}

theorem map (f : Mat κ ν) : IsExpr A X → IsExpr A fun u => (X u).map f := fun ⟨U, m, Y, h, e⟩ =>
  ⟨U, f.app m, Y, h, fun u => by ext; simp [e, map_app]⟩

end IsExpr
end

end GaussianFoundations.Cat.Frames
