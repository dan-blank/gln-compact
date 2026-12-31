import GaussianModel.SteinbergRankThree.Frobenius.Defs
import GaussianModel.SteinbergRankThree.Shimura.WeilGroup.ArtinMap
import GaussianModel.SteinbergRankThree.Automorphic.Congruence
import GaussianModel.SteinbergRankThree.ConstantExtension.ArtinMap
import GaussianModel.SteinbergRankThree.ArithmeticGroup.Eigenforms.Twist
import GaussianModel.Foundations.CompactLieGroups.Basic

namespace SteinbergRankThree.Frobenius
open GaussianFoundations GaussianFoundations.Integers GaussianFoundations.Places Filter Topology Matrix ComplexConjugate
open GaussianFoundations.Ideles (Place DegOne pnorm)
open GaussianFoundations.Motives (Qbar)

variable {Z Z' : Flow} {F : Type} [Field F] [NumberField F]

@[simps] noncomputable def bar {d : ℕ} : unitaryGroup (Fin d) ℂ →ₜ* unitaryGroup (Fin d) ℂ where
  toFun := UnitaryGroup.map_star
  map_one' := Subtype.ext (map_one (starRingEnd ℂ).mapMatrix)
  map_mul' a b := Subtype.ext (map_mul (starRingEnd ℂ).mapMatrix a.1 b.1)
  continuous_toFun := (continuous_subtype_val.matrix_map continuous_star).subtype_mk _

variable {L : Lin} [World L] [Sheaves L] [Places L] [Integers.Large L] {Θ : Integers.Theta L} {N : Cover Θ Z}

variable [Datum] {W : Weil Z} {l : Filter (Prime W)} {div : Place E → L.Div}

end SteinbergRankThree.Frobenius
