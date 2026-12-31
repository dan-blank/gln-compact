import GaussianModel.FormsAsCovers.Statement
import GaussianModel.FormsAsCovers.Correspondence.PrimeMeans
import GaussianModel.RankTwo.Automorphic.Covers.Defs

noncomputable section
namespace FormsAsCovers.Close
open GaussianFoundations Filter LanglandsGroupTheory
open GaussianFoundations.Ideles (Place pnorm DegOne)
open FormsOfAllRanks.Statement (Eigenform)
variable {F : Type} [Field F] [NumberField F] {L : Lin} [World L] {n : ℕ}

def realPart (f : Eigenform n F) (v : Place F) : ℝ := (∑ i, f.α v i).re

structure Belongs (Θ : Integers.Theta L) {Z : Flow} (Fr : DegOne F → Z) : Prop where
  pos (v) : Z.pos (Fr v) = Real.log (pnorm v.1)
  char {d χ} : Automorphic.IsChar d χ → ∃ α : Place F → Multiset ℂ, Represents Θ α ∧ ∀ᶠ v in cofinite, χ (Fr v) = (α v.1).sum

def Uncorrelated (Θ : Integers.Theta L) (b : Place F → ℝ) : Prop := ∀ ⦃Z : Flow⦄ ⦃Fr : DegOne F → Z⦄, Belongs Θ Fr → Spreads Fr b 0

end FormsAsCovers.Close
