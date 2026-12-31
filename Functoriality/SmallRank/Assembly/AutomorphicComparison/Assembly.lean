import Functoriality.SmallRank.Assembly.AutomorphicComparison.LocalNonvanishing
import Functoriality.SmallRank.Assembly.AutomorphicComparison.ExponentBound
import Functoriality.SmallRank.AutomorphicForms.PoincareSeries.LocallyUniformSeries
import Functoriality.SmallRank.AutomorphicForms.PoincareSeries.LocalBounds
import Functoriality.SmallRank.AutomorphicForms.PoincareSeries.CentralCharacters
import Functoriality.SmallRank.LFunctions.LocalFactors.LaurentEntire
import Functoriality.SmallRank.LFunctions.LocalFactors.IdealEigenvectors
import Functoriality.SmallRank.LFunctions.LocalFactors.RationalSeries
import Functoriality.SmallRank.AutomorphicForms.ConstantTerms.FixedComponents
import Functoriality.SmallRank.Adeles.AdelicGroups.ProductMeasures
import Functoriality.SmallRank.PadicGroups.LocalSections.SphericalProperties
import Functoriality.SmallRank.PadicGroups.LocalSections.OpenCell
import Functoriality.SmallRank.LFunctions.LocalZetaIntegrals.UnramifiedComputation
import Functoriality.SmallRank.LFunctions.LocalZetaIntegrals.TrilinearForm
import Functoriality.SmallRank.LFunctions.LocalSections.SphericalTranslates
import Functoriality.SmallRank.RealGroups.HarishChandraXi.UnipotentIntegralBound
import Functoriality.SmallRank.Heights.RationalPoints.BoundedHeightCount
import Functoriality.SmallRank.AutomorphicForms.PoincareSeries.GammaFactorGrowth
import Functoriality.SmallRank.AutomorphicForms.PoincareSeries.KernelNonvanishing
import Functoriality.SmallRank.AutomorphicForms.PoincareSeries.MinkowskiPairingBruhat
import Functoriality.SmallRank.AutomorphicForms.PoincareSeries.LatticeSums
import Functoriality.SmallRank.AutomorphicForms.PoincareSeries.Main
import Functoriality.SmallRank.AutomorphicForms.WeilRepresentation.PureTensorIntegrals
import Functoriality.SmallRank.AutomorphicForms.ConstantTerms.FiniteDifferences
import Functoriality.SmallRank.AutomorphicForms.ConstantTerms.BlockAlgebra
import Functoriality.SmallRank.AutomorphicForms.ConstantTerms.AnnihilatingPolynomials
import Functoriality.SmallRank.PadicGroups.WhittakerAsymptotics.GeneralLinearBounds
import Functoriality.SmallRank.AutomorphicForms.CuspFormSeparation.SectionLifting
import Functoriality.SmallRank.AutomorphicForms.CuspFormSeparation.HeckeOperators
import Functoriality.SmallRank.AutomorphicForms.CuspFormSeparation.ReynoldsOperator
import Functoriality.SmallRank.AutomorphicForms.ThetaSeries.Main
import Functoriality.SmallRank.AutomorphicForms.GenuineSections.DualWhittakerModels
import Functoriality.SmallRank.LFunctions.ZetaIntegralNonvanishing.GenuineFunction
import Functoriality.SmallRank.LFunctions.ZetaIntegralNonvanishing.MatrixIdentities
import Functoriality.SmallRank.LFunctions.ZetaIntegralNonvanishing.ExtensionFromFiniteVectors
import Functoriality.SmallRank.LFunctions.Unfolding.GlobalUnfolding
import Functoriality.SmallRank.AutomorphicForms.GlobalIntertwiningOperator.WhittakerContinuity
import Functoriality.SmallRank.LFunctions.Unfolding.FunctionalEquationOnLine
import Functoriality.SmallRank.AutomorphicForms.GlobalIntertwiningOperator.GodementConvergence
import Functoriality.SmallRank.PadicGroups.MetaplecticCover.SignedPermutations
import Functoriality.SmallRank.PadicGroups.MetaplecticCover.ModulusCharacter
import Functoriality.SmallRank.PadicGroups.Exponents.GeneralLinear
import Functoriality.SmallRank.PadicGroups.GenericIrreducibility.AdmissibleUnitary
import Functoriality.SmallRank.PadicGroups.IntertwiningOperators.WhittakerCompatibility
import Functoriality.SmallRank.PadicGroups.IntertwiningOperators.PolynomialFamilies
import Functoriality.SmallRank.PadicGroups.GeometricLemma.Main
import Functoriality.SmallRank.GaloisRepresentations.ImprimitiveImage.Arithmetic
import Functoriality.SmallRank.Algebra.Ultrapatching.Ultralimits
import Functoriality.SmallRank.GaloisRepresentations.ImprimitiveImage.PoitouTateCriterion
import Functoriality.SmallRank.AutomorphicForms.TemperedForms.IntermediateStatements
section
open Finset Filter
namespace AutomorphicComparison
open SymmetricPowerDeduction SymmetricPowerDeduction.Loc SymmetricPowerDeduction.AutomorphicData
variable {W : AutomorphicData} {R : LLC W} {K : TotallyRealSubfield} {n : ℕ} {lam : TotallyRealFieldInfinitePlace K → Fin n → ℕ} {v₀ : TotallyRealFieldFinitePlace K}
noncomputable def Lof (n : ℕ) (κ : ℝ) : ℕ := ⌈max κ 0 * (n * (n + 1))⌉₊ + 1
theorem lt_Lof (hn : 1 ≤ n) (κ : ℝ) : max κ 0 < 2 * (Lof n κ) / (n * (n + 1)) := by
  have h : (0 : ℝ) < n * (n + 1) := by positivity
  rw [lt_div_iff₀ h, Lof]
  have := Nat.le_ceil (max κ 0 * (n * (n + 1)))
  have h2 : (0 : ℝ) ≤ ⌈max κ 0 * (n * (n + 1))⌉₊ := Nat.cast_nonneg _
  push_cast; linarith
noncomputable def Glob.up (G : Glob R K n lam v₀) (I : G.Inputs) (hn : 1 ≤ n) (κ : ℝ)
    (hs : ∀ w, Spread (Lof n κ) (lam w)) : SymplecticTransfer.Sigma0 K.K {v₀} n (max κ 0) where
  re := G.σ0.re
  decay w := lem13b n _ _ _ _ hn I.ab.kostant I.ab.xi I.xi (hs w) (G.lead w) (le_max_right _ _) (lt_Lof hn κ)
  fin := G.σ0.fin
  sc := G.σ0.sc
theorem sum_card (β : SymplecticTransfer.Blocks n) : ∑ i, Fintype.card (β.B i) = n := by
  rw [← Fintype.card_sigma, Fintype.card_congr (Equiv.sigmaFiberEquiv β.blk), Fintype.card_fin]
end AutomorphicComparison
end
section
namespace AutomorphicComparison
open SymmetricPowerDeduction SymmetricPowerDeduction.Loc SymmetricPowerDeduction.AutomorphicData
def SquareIntegrableParameterBounded {W : AutomorphicData} (R : LLC W) : Prop := ∀ (K : TotallyRealSubfield) (v : TotallyRealFieldFinitePlace K) (ι : Type) [Fintype ι] [DecidableEq ι]
  (δ : SymplecticTransfer.SqInt v ι) (t : ℝ), Nonempty ι → ∃ a, R.rec' ((squareIntegrableRep δ).tw (t * Complex.I)) = {(a, 0)}
end AutomorphicComparison
end
