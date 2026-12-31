import GaussianModel.SteinbergRankThree.GaussPoints.CellLists.NearlyGenericPoints
import GaussianModel.SteinbergRankThree.GaussPoints.OrderCalculus.Orders
import GaussianModel.SteinbergRankThree.Separation.Contacts.RegularValues

noncomputable section
namespace SteinbergRankThree.Gauss.Lists
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Divisor Filter Topology Finset Fibre RankTwoForms RankTwoForms.ValuedField
open scoped Pointwise

variable {F : Lin} [Tensor F] [Complete F] {G : HaarGroup} {P : Type} [MulAction G P] {S : Surface F G P} (v : S.Var)

def Tame [SmallTileData G] (A : F.Sub Unit) (δ : ℝ) : Prop := ∀ t : Finset (Question v), ∀ᶠ t' : Finset (Question v) in atTop, ∀ᶠ B in faithful v.const,
  ∀ (y : B.Rat) (w : B.Arc) (Y), w.centre.gap y A ≤ δ → Answers t' y.type Y → Answers t w.centre.type Y

variable {v} [IsRich F]

end SteinbergRankThree.Gauss.Lists
