import GaussianModel.FiniteCovers.Assembly.GoodPrimes
import GaussianModel.FiniteCovers.CuspForms.Main
import GaussianModel.LanglandsGroup.AutomorphicForms.GL1
import GaussianModel.RankTwo.Automorphic.AdjointSquare.Main
import GaussianModel.RankTwo.Automorphic.FourthMoment.Main
import GaussianModel.RankTwo.Automorphic.Shimura.Main
import GaussianModel.RankTwo.Automorphic.TensorProducts.Main
import GaussianModel.LanglandsGroup.AutomorphicForms.GL1

namespace FiniteCoverTheory.Join
open GaussianFoundations GaussianFoundations.Integers LanglandsGroupTheory FiniteCoverTheory.Statement

variable {L : Lin} [World L] [Integers.Large L] {F : Type} [Field F] [NumberField F]

theorem represents_character (h : Equipped L) (Θ : Integers.Theta L) (χ : Ideles.Class F →ₜ* Circle) :
    Represents Θ fun v : Ideles.Place F => {(χ (Ideles.primeClass v) : ℂ)} :=
  have ⟨O, copy⟩ := h.exists_origin Integers.Large.swaps
  (copy.inherits.reaches (reaches_self (P := fun _ _ Θ => Represents Θ _)
    ((hasClassFields_ground O.codes (Classical.arbitrary _)).represents_ideles χ))).represents h.hard Θ

end FiniteCoverTheory.Join
