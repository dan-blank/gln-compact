import GaussianModel.MaassForms.Variety.Axiomatic.Sheaves.ClassRelations
import GaussianModel.MaassForms.RichFields.Cancellation
import GaussianModel.SteinbergRankThree.HodgeIndex.RiemannTheorem.MapsFromRoofs

namespace SteinbergRankThree.Descent.Flat

open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub
open Varieties.Printed.Sheaves (image_inf image_le_self)

variable {Ω : Lin} [Tensor Ω] {k F : SubField Ω} {M N J Q Y Z : Ω.Sub Unit} {f : Ω.Map Unit Unit} {ε Λ : ℝ} {ι κ : Type} [Finite ι] [Finite κ]

variable [Complete Ω] (r : k.Rich)

variable (k) in
structure Normal (M Y Z Q : Ω.Sub Unit) (φ : Ω.Map Unit Unit) : Prop where
  const : k Q
  map : k φ.graph
  indep : Indep Z Q
  rk_eq : rk Q = rk M
  image : φ.image Q = M
  kernel : Z ⊓ Q = φ.preimage Y ⊓ Q

include r

end SteinbergRankThree.Descent.Flat
