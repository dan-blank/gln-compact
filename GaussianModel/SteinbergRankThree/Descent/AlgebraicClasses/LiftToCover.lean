import GaussianModel.SteinbergRankThree.Descent.AlgebraicClasses.BoundedMultiplicity
import GaussianModel.RankTwo.Algebraicity.Blinding.Main
import GaussianModel.SteinbergRankThree.Descent.RuledSurface.Defs
import GaussianModel.SteinbergRankThree.Descent.RuledSurface.Packings.CellClass.Main
import GaussianModel.SteinbergRankThree.Descent.RuledSurface.Packings.Nagata.ExpectedVolume
import GaussianModel.SteinbergRankThree.Descent.RuledSurface.Identification
import GaussianModel.SteinbergRankThree.Descent.RuledSurface.Boxes.FineLineBundles
import GaussianModel.SteinbergRankThree.Descent.RuledSurface.Heights.Degrees.ConstantFactor
import GaussianModel.SteinbergRankThree.Descent.RuledSurface.Heights.Degrees.NefHeight
import GaussianModel.SteinbergRankThree.Descent.RuledSurface.Heights.SubsheafSections.Kernel
import GaussianModel.SteinbergRankThree.HodgeIndex.Untwisting.KernelProduct
import GaussianModel.SteinbergRankThree.HodgeIndex.DimensionCount.Bogomolov
import GaussianModel.SteinbergRankThree.Descent.RuledSurface.Ruling
import GaussianModel.RankTwo.GenericSurface.FunctionField.UltraproductTypes
import GaussianModel.SteinbergRankThree.Descent.RuledSurface.Comparison.Main
import GaussianModel.SteinbergRankThree.Descent.AlgebraicClasses.Representation.HilbertSpace
import GaussianModel.SteinbergRankThree.Picard.Defs
import GaussianModel.SteinbergRankThree.Picard.AdicFieldExtensions
import GaussianModel.SteinbergRankThree.Frames.BaseChange
import GaussianModel.SteinbergRankThree.Descent.RuledSurface.Packings.GenericPoints.SpecialPoints
import GaussianModel.SteinbergRankThree.ConstantExtension.SmallField.Defs

namespace SteinbergRankThree
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Nullstellensatz GaussianFoundations.Integers Maass Descent MeasureTheory

variable [Datum] {Z : Flow} {k K : Lin} [Tensor k] [Complete k] [IsRich k] [Tensor K] [Complete K] [IsRich K] {W : Weil Z} {σ : Galois.Action Z k}

structure Model.Descended (𝓜 : Model W σ) (f : SteinbergForm) where
  (L K : Lin)
  [world : World L]
  [sheaves : Sheaves L]
  [places : Places L]
  [large : Integers.Large L]
  [tensor : Tensor K]
  [complete : Complete K]
  [rich : IsRich K]
  Θ : Integers.Theta L
  Z' : Flow
  N : Cover Θ Z'
  hom : Z' →ₜ* Z
  onto : Function.Surjective hom
  pos (z) : Z.pos (hom z) = Z'.pos z
  div : Ideles.Place E → L.Div
  arithmetic : Constants.Arithmetic N ((W.comap hom onto pos).artin embE) div
  euler : (W.comap hom onto pos).IsEuler N
  act : Galois.Action Z' K
  emb : SitedFieldEmbedding K L
  mem {ι : Type} [Finite ι] (X : K.Sub ι) : N.field (emb X)
  act_emb {ι : Type} [Finite ι] (z) (X : K.Sub ι) : N.act z (emb X) = emb (act z X)
  base : SitedFieldEmbedding k K
  act_base {ι : Type} [Finite ι] (z) (X : k.Sub ι) : act z (base X) = base (σ (hom z) X)
  model : Model (W.comap hom onto pos) act
  change : 𝓜.Extends model base hom
  algebraic : Frobenius.Algebraic model.classes f

namespace Model

attribute [instance] Descended.world Descended.sheaves Descended.places Descended.large Descended.tensor Descended.complete Descended.rich

end Model
end SteinbergRankThree
