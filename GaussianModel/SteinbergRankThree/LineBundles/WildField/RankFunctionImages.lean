import GaussianModel.SteinbergRankThree.LineBundles.WildField.InnerSymmetries02
import GaussianModel.SteinbergRankThree.LineBundles.Curves.RankFunctions.Realisation
import GaussianModel.SteinbergRankThree.LineBundles.Curves.LengthRules
import GaussianModel.Foundations.Ultralimits.Quotient

noncomputable section

namespace SteinbergRankThree.Bundles.DeFinettiTheory

open GaussianFoundations Lin.Sub Curves CategoryTheory
open GaussianFoundations.Laurent (Op)

variable {C : Type*} [Category.{0} C] [Preadditive C] {good : C → Prop} (ρ : Rank good)

structure Images (A : C) (s : Set C) where
  N : Lin
  [ranked : Ranked N]
  op : End A →+* Op N
  im {P : C} : (P ⟶ A) → N.Sub Unit
  rk_im {P : C} (u : P ⟶ A) : P ∈ s → rk (im u) = ρ.rk u / ρ.size A
  im_comp {P : C} (u : P ⟶ A) (r : End A) : P ∈ s → im (u ≫ r) = (toMap (op r)).image (im u)
  comp_le {P Q : C} (v : P ⟶ Q) (u : Q ⟶ A) : P ∈ s → Q ∈ s → im (v ≫ u) ≤ im u
  add_le {P : C} (u v : P ⟶ A) : P ∈ s → im (u + v) ≤ im u ⊔ im v

attribute [instance] Images.ranked

end SteinbergRankThree.Bundles.DeFinettiTheory
