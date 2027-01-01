import GaussianModel.SteinbergRankThree.PadicHalfSpace.CoefficientFields
import GaussianModel.MaassForms.AdicConstants.Calculus
import GaussianModel.RankTwo.Foundations.ValuedFields.Fibre
import GaussianModel.RankTwo.Foundations.ValuedFields.Support
import GaussianModel.MaassForms.Reduction.Valuation.ResidueField
import GaussianModel.MaassForms.Reduction.ValuationRanks.PoleRanks
import GaussianModel.RankTwo.Foundations.ValuedLimits.Basic
import GaussianModel.MaassForms.RichFields.CountableSaturation
import GaussianModel.MaassForms.AdicConstants.Completion.PadicMatrices
import GaussianModel.MaassForms.AdicConstants.LargeMatrices.AllNumberFields
import GaussianModel.SteinbergRankThree.Labels.Jets
import GaussianModel.RankTwo.BaseField.Existence.NumberFieldCodesDefs
import GaussianModel.RankTwo.SecondReduction.Orbits.Galois.MergingSites
import GaussianModel.MaassForms.HardSubspace.Existence

noncomputable section

namespace SteinbergRankThree
open GaussianFoundations GaussianFoundations.Galois Maass RankTwoForms Half Filter MeasureTheory
open GaussianFoundations.Motives (HasReadings)

structure Origin where
  τ : Scale
  L : Lin
  [world : World L]
  [isLarge : Integers.Large L]
  [readings : HasReadings L]
  W : AllFields τ L
  codes : RayClassTheory.Ground W
  separating : HardSubspace₂.Separating (Neutral : Class L)
  dvd (n : ℕ+) : ∀ᶠ i in τ.𝒰, (n : ℕ) ∣ τ.N i

attribute [instance] Origin.world
attribute [instance] Origin.isLarge Origin.readings

structure Origin.Stretch (O : Origin) where
  𝒯 : Ultrafilter ℕ
  e : ℕ → ℕ+
  tendsto : Tendsto (fun n => (e n : ℕ)) 𝒯 atTop
  L : Lin
  [world : World L]
  Λ : ModelUltralimit 𝒯 (fun _ => O.L) (fun n => e n) L

namespace Origin.Stretch
attribute [instance] world
variable {O : Origin} (S : O.Stretch)

abbrev τ : Scale := O.τ.stretch S.𝒯 S.e

abbrev W : AllFields S.τ S.L := .stretch S.Λ fun _ => O.W

instance : HasReadings S.L := Motives.ChargedBitReadingsExist.limit S.Λ.toEquivariantLimit fun _ => O.readings

end Origin.Stretch

variable [Datum]






end SteinbergRankThree
