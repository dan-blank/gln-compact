import GaussianModel.FormsAsCovers.ShearedStability.RankBounds.TwistedQuotients
import GaussianModel.Ramanujan.Stability.Heart

noncomputable section
namespace FormsAsCovers.Shear
open CategoryTheory Limits Real Set RamanujanBound RamanujanBound.Slicing RamanujanBound.Descent ZeroObject

variable {D : Type*} [Category D] [Preadditive D] [HasZeroObject D] [HasShift D ℤ] [∀ n : ℤ, (shiftFunctor D n).Additive]
  [Pretriangulated D] {σ : Stability D} {up : D ⥤ D} [up.CommShift ℤ] [up.IsTriangulated] {x y : ∀ E, E ⟶ up.obj E}
  {A B A' B' G J M S U Z : D} {β θ r r' : ℝ}

structure IsCentral (up : D ⥤ D) (x : ∀ E, E ⟶ up.obj E) : Prop where
  comm {A B : D} (f : A ⟶ B) : f ≫ x B = x A ≫ up.map f
  map (E : D) : up.map (x E) = x (up.obj E)
  shift (E : D) : ∃ e, (x E)⟦(1 : ℤ)⟧' ≫ e = x (E⟦(1 : ℤ)⟧)

structure IsPencil (up : D ⥤ D) (x y : ∀ E, E ⟶ up.obj E) : Prop where
  left : IsCentral up x
  right : IsCentral up y
  tri (E : D) : IsTri (biprod.lift (x E) (y E)) (biprod.desc (y (up.obj E)) (-x (up.obj E)))

variable [IsTriangulated D]

end FormsAsCovers.Shear
