import GaussianModel.Foundations.Nullstellensatz.Flat.Basic
import GaussianModel.MaassForms.RichFields.HallStatement
import GaussianModel.MaassForms.RichFields.UltralimitMaps

noncomputable section

namespace SteinbergRankThree.Descent

open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Nullstellensatz Maass Lin.Sub Filter

variable {K F Ω : Lin} [Tensor K] [Tensor F] [Tensor Ω] {J : Type} {S P : Set Site} {ε : ℝ}

structure FlatAmalgam (e : SitedFieldEmbedding K F) where
  (N E : Lin)
  [tensorN : Tensor N]
  [completeN : Complete N]
  [isRich_amalgam : IsRich N]
  [tensorE : Tensor E]
  [completeE : Complete E]
  [isRich_base : IsRich E]
  base : SitedFieldEmbedding K N
  left : SitedFieldEmbedding N E
  right : SitedFieldEmbedding F E
  flat : FlatExt base
  comm : left.comp base = right.comp e

attribute [instance] FlatAmalgam.tensorN FlatAmalgam.completeN FlatAmalgam.isRich_amalgam FlatAmalgam.tensorE FlatAmalgam.completeE FlatAmalgam.isRich_base

end SteinbergRankThree.Descent
