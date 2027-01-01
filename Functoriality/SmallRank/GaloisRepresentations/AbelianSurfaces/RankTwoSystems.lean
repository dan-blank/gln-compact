import Mathlib
import Functoriality.SmallRank.EllipticCurves.TateModule.TorsionFields
import Functoriality.SmallRank.Statements.UnitaryShimura.WeilCohomology
import AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.GoodReductionJacobian.RelativeGroupLawPoints
import AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.GoodReductionJacobian.RelativeGroupLawBaseChange
import AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.ProjectiveSpace.ProjPresentation
import AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.GoodReductionJacobian.RelativePicardZero
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.EndomorphismDegree.JacobianEulerCharacteristicLeadingCoefficient
import AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.EllipticCurve.TateModule
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.TorsionSubschemes.JacobianKernelRank
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.RationalPoints.LiftAlongSurjective
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.RationalPoints.FinitePointsOfFinite
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.GaloisRepresentations.TateModule.BasisAndProjectionSurjectiveTorsion
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.Homomorphisms.JacobianExtensionFromGenericFibre
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.RiemannRoch.JacobianEulerCharacteristicOfTensorPower
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.EulerCharacteristic.IsoInvariance
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.EulerCharacteristic.SectionsRankOfVanishing
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.PolarisationKernel.FiniteOfFiniteBySections
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.Polarisation.TensorPowerVanishing
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.FibreSections.OverField
import AlgebraicGeometry.CurvesAndAbelianSchemes.Proofs.Schemes.InvertibleTensorSection
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.ProjPresentation.Pullback
import Functoriality.SmallRank.GaloisRepresentations.SerreFontaineMazur.EqualTracesConjugate
import Functoriality.SmallRank.Statements.SolubleTransfers.Statement
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.RelativeGroupLaw.JacobianImageOfHomomorphism
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.RelativeGroupLaw.JacobianSmoothOfCharZero
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.AlgebraicGroupStructure.JacobianQuasiRetractionOntoProperSubgroup
import Functoriality.SmallRank.GaloisRepresentations.ModularityWeightTwo.CyclicDescent
import Functoriality.SmallRank.EllipticCurves.TateModule.Main
import Functoriality.SmallRank.Curves.DiagonalCurves.PlacesAndInertia
import Functoriality.SmallRank.EllipticCurves.GaloisImage.ImaginaryQuadraticHeckeCharacter
import Functoriality.SmallRank.GaloisRepresentations.ModularityWeightTwo.PowerSums
import Functoriality.SmallRank.EllipticCurves.GaloisImage.SplitPrimes
import Functoriality.SmallRank.EllipticCurves.GaloisImage.Defs
import Functoriality.SmallRank.EllipticCurves.ComplexMultiplication.InertPlaces
import Functoriality.SmallRank.GaloisRepresentations.GlobalLifts.Adequacy
import Functoriality.SmallRank.NumberFields.Towers.CMFields
import Functoriality.SmallRank.GaloisRepresentations.LocalLiftingRings.AnalyticCurves
section
open CharactersWithLocalConditions AutomorphyLiftingStatement Polynomial NumberField Topology
open EllipticTateModule (IsOpenKernelHom ez um IsComplexConjugation₄ SplC normOfPlaceUnder IsQuadraticExtensionFld Full)
open scoped Classical Matrix Pointwise
noncomputable section
namespace AbelianSurfaceModularity.RankTwoSystemDeterminantField
variable {l : ℕ} [Fact l.Prime]
lemma gle {k k' : Fld} (h : k ≤ k') : Gal k' ≤ Gal k := fun _ hg => mem_Gal.2 fun x hx => mem_Gal.1 hg x (h hx)
def th (s : Rep 2 ℤ_[l]) (g : G) : ℤ_[l]ˣ := Matrix.GeneralLinearGroup.det (s g) * (ez l g)⁻¹
variable {k M : Fld} {a d : Ideal Zb → M} {B : Finset ℕ} {lam : M →+* ℚ_[l]} {s : Rep 2 ℤ_[l]}
def fe (k k' : Fld) (P : Ideal Zb) : ℕ := Nat.log (normOfPlaceUnder k P) (normOfPlaceUnder k' P)
variable {k' : Fld}
lemma qP_eq_qP_pow_fe [NumberField k] [NumberField k'] (h : k ≤ k') {P : Ideal Zb} (hP : P.IsMaximal) : normOfPlaceUnder k' P = normOfPlaceUnder k P ^ fe k k' P := by
  have q1 : 1 < normOfPlaceUnder k P := (WeilDeligneTheory.weil.phi (AutomorphicRepresentationsGL.ptk k P hP)).2.2.1
  rw [fe, EllipticTateModule.UnitaryHeckeCharacterCM.CyclicExtensionFrobenius.qP_eq_qP_pow_fd h P hP, Nat.log_pow q1]
lemma fr_pow [NumberField k] [NumberField k'] (h : k ≤ k') {P : Ideal Zb} (hP : P.IsMaximal) {φ φ' : G} (f : IsFrob k P φ)
    (f' : IsFrob k' P φ') : (φ ^ fe k k' P)⁻¹ * φ' ∈ Ine P ⊓ Gal k := by
  refine Subgroup.mem_inf.2 ⟨?_, (Gal k).mul_mem ((Gal k).inv_mem ((Gal k).pow_mem f.1 _)) (gle h f'.1)⟩
  have key : ∀ y, Ideal.Quotient.mk P (φ ^ fe k k' P • y) = Ideal.Quotient.mk P y ^ normOfPlaceUnder k' P := fun y => by
    have := Ideal.Quotient.eq.2 (PolarisedDeformation.ke.frob_pow f (fe k k' P) y)
    rw [map_pow] at this
    rw [qP_eq_qP_pow_fe h hP]
    exact this
  have q1 : 1 < normOfPlaceUnder k' P := (WeilDeligneTheory.weil.phi (AutomorphicRepresentationsGL.ptk k' P hP)).2.2.1
  show ∀ x, ((φ ^ fe k k' P)⁻¹ * φ') • x - x ∈ P
  intro x
  have := hP.isPrime
  rw [← Ideal.Quotient.eq_zero_iff_mem]
  have a : φ ^ fe k k' P • (((φ ^ fe k k' P)⁻¹ * φ') • x - x) = φ' • x - φ ^ fe k k' P • x := by simp [smul_sub, smul_smul]
  have b := key (((φ ^ fe k k' P)⁻¹ * φ') • x - x)
  rw [a, map_sub, key x, Ideal.Quotient.eq.2 (f'.2 x), map_pow] at b
  have b' : Ideal.Quotient.mk P (((φ ^ fe k k' P)⁻¹ * φ') • x - x) ^ normOfPlaceUnder k' P = 0 := by rw [← b]; exact sub_self _
  exact (pow_eq_zero_iff (by omega)).1 b'
end AbelianSurfaceModularity.RankTwoSystemDeterminantField
end
end
section
open CharactersWithLocalConditions AutomorphyLiftingStatement Polynomial NumberField Topology
open EllipticTateModule (IsOpenKernelHom ez um IsComplexConjugation₄ SplC normOfPlaceUnder IsQuadraticExtensionFld Full)
open TotallyRealModularity.ResidualImagePowerSums (ps ps_map ps_eq ps_int)
open scoped Classical Matrix Pointwise
noncomputable section
namespace AbelianSurfaceModularity.RankTwoSystemDeterminantField
variable {l : ℕ} [Fact l.Prime] {k k' M : Fld} {a d : Ideal Zb → M} {B : Finset ℕ} {lam : M →+* ℚ_[l]} {s : Rep 2 ℤ_[l]}
def ap (k k' : Fld) (a d : Ideal Zb → M) (P : Ideal Zb) : M :=
  if d P ^ fe k k' P = (normOfPlaceUnder k P : M) ^ fe k k' P then ps (a P) (d P) (fe k k' P) else 0
end AbelianSurfaceModularity.RankTwoSystemDeterminantField
end
end
