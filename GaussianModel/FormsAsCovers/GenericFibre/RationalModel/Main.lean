import GaussianModel.FormsAsCovers.RankModules.AlmostRationalModules
import GaussianModel.FormsAsCovers.RankModules.Charts.HomologicalFunctor
import GaussianModel.FormsAsCovers.HallTheorem.NaturalSubspaces
import GaussianModel.FormsAsCovers.ShearedStability.GoodSheaves.AdditiveBounds
import GaussianModel.Ramanujan.Field.Brackets.LinearAlgebraOfObject
import GaussianModel.Ramanujan.LengthCategory.Homology

noncomputable section
namespace FormsAsCovers.GenericFibreTheory
open CategoryTheory Limits RamanujanBound RamanujanBound.OfObject GaussianFoundations FormsAsCovers.Tuples FormsAsCovers.Labels
open GaussianFoundations.Laurent (Op Products)
open FormsAsCovers.Tuples.Stable (exc_img_eq_exc_pre exc_img_img_le)

variable {C : Type} [SmallCategory C] [Abelian C] {A B T Y : C}

def span (f : A ⟶ Y) : (lin Y).Sub Unit := ⟨(ev fun _ => f).range, A, _, fun _ => .rfl⟩

variable [Length C]

instance instRankedLinOfFactLtRealOfNatLen [p : Fact (0 < len Y)] : Ranked (lin Y) := ranked p.out

variable [Fact (0 < len Y)]

variable {D : Type*} [Category D] [Preadditive D] (H : D ⥤ C) [H.Additive] {N : D}

end FormsAsCovers.GenericFibreTheory
