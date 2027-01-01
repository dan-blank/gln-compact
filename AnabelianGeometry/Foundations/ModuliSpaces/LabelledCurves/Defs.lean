import Mathlib
import AnabelianGeometry.Foundations.Statements.ProLReconstruction.AbsoluteGaloisGroup
import AnabelianGeometry.Foundations.FundamentalGroups.GenericTower.Defs
import AnabelianGeometry.Foundations.Statements.MarkedCurves.WeilSchmidt
import AnabelianGeometry.Foundations.CurvesGoodReduction.Tower.KrullTopology
import AnabelianGeometry.Foundations.Assembly.Reconstruction.Main
import AnabelianGeometry.Foundations.GaloisCohomology.KummerReadings.FunctionModule
import AnabelianGeometry.Foundations.FunctionFields.DivisorNorm.DiscreteValuationRing
import AnabelianGeometry.Foundations.Valuations.RationalFunctionFieldPlaces.RootResidue
import AnabelianGeometry.Foundations.Valuations.RationalFunctionFieldPlaces.FrobeniusOrbits
import AnabelianGeometry.Foundations.Valuations.RationalFunctionFieldPlaces.RootMultiplicity
import AnabelianGeometry.Foundations.RepresentationTheory.SumsOfLinearCharacters.FourierParseval
import AnabelianGeometry.Foundations.Curves.UnramifiedExtensions.ResidueFields
import AnabelianGeometry.Foundations.Curves.Valuations.GaloisExtensions.Transitivity
import AnabelianGeometry.Foundations.FundamentalGroups.GenericPointLifts.Statement
import AnabelianGeometry.Foundations.FundamentalGroups.RepresentationPullback.IntegralNeighbourhood
import AnabelianGeometry.Foundations.FundamentalGroups.FrobeniusCorrespondenceOneClass.DegreeHomomorphism
import AnabelianGeometry.Foundations.GaloisCohomology.KummerDatum.Main
import AnabelianGeometry.Foundations.FieldTheory.FiniteConstants.Main
import AnabelianGeometry.Foundations.FieldTheory.ConstantFieldExtension.FunctionField
import AnabelianGeometry.Foundations.FieldTheory.ConstantFieldExtension.InducedAutomorphism
import AnabelianGeometry.Foundations.FundamentalGroups.FrobeniusEigenvectors.PicardTorsion
import AnabelianGeometry.Foundations.Curves.KummerPicardTorsion.KummerStatements
import AnabelianGeometry.Foundations.Curves.InertiaFixedRoots.FixedField
import AnabelianGeometry.Foundations.Curves.InertiaFixedRoots.TameInertiaElement
import AnabelianGeometry.Foundations.Curves.NetOfFunctions.LinearCombination
import AnabelianGeometry.Foundations.Curves.GoodReduction.EqualCharacteristicLemmas
import AnabelianGeometry.Foundations.CurvesGoodReduction.KernelOfReduction.Representation
import AnabelianGeometry.Foundations.Curves.Curves.RiemannRoch.PrincipalDegreeZero
import AnabelianGeometry.Foundations.Curves.PicardFrobenius.ActionOfPowers
import AnabelianGeometry.Foundations.FundamentalGroups.MobiusKummerClass.PlacesAboveFinite
import AnabelianGeometry.Foundations.FundamentalGroups.ConstantMapUniqueness.MissedPlaces
import AnabelianGeometry.Foundations.Curves.FunctionFibres.Divisors
import AnabelianGeometry.Foundations.Curves.DivisorPullback.Defs
import AnabelianGeometry.Foundations.Curves.KummerPlaces.ConstantResidues
import AnabelianGeometry.Foundations.FundamentalGroups.ConstantMapUniqueness.FiniteLevels
import AnabelianGeometry.Foundations.FundamentalGroups.OpenImage.GeometricAutomorphisms
import AnabelianGeometry.Foundations.Curves.Chebotarev.Defs
import AnabelianGeometry.Foundations.Curves.Chebotarev.ClassCountStatements
import AnabelianGeometry.Foundations.Curves.ChebotarevClassCount.Main
import AnabelianGeometry.Foundations.Curves.InvariantDivisorDegree.SchmidtMain
import AnabelianGeometry.Foundations.WildCovers.ZeroDivisorDegree.ExistenceOfZero
import AnabelianGeometry.Foundations.Curves.ChebotarevDegree.ConstantExtension
import AnabelianGeometry.Foundations.FieldTheory.FrobeniusOnConstants.Main
import AnabelianGeometry.Foundations.FieldTheory.ConstantFieldDegree.ProfiniteFrobeniusExtension
import AnabelianGeometry.Foundations.FundamentalGroups.Descent.FiniteData
import AnabelianGeometry.Foundations.Assembly.FiniteClasses.AbstractFrame
import AnabelianGeometry.Foundations.Statements.MarkedCurves.AbstractCalculus
import AnabelianGeometry.Foundations.FieldTheory.Ultraproduct.Defs
import AnabelianGeometry.Foundations.FundamentalGroups.GenusZeroMaximalIdeal.Statement
import AnabelianGeometry.Foundations.Families.DefinableFunctions.ClosureProperties

namespace PadicSections
namespace G
namespace LabelledCurveModuli
open B HR
noncomputable section
structure Cu (k : Type) [Field k] (n : ℕ) where
  L : Type
  A : Type
  [fL : Field L] [fA : Field A] [akL : Algebra k L] [aLA : Algebra L A]
  S : Fin n → HPlace k L
attribute [instance] Cu.fL Cu.fA Cu.akL Cu.aLA
variable {k : Type} [Field k] {n l : ℕ} (X : Cu k n)
abbrev Cu.G : Type := X.A ≃ₐ[X.L] X.A
def Cu.c (a : k) : X.A := algebraMap X.L X.A (algebraMap k X.L a)
def Cu.CarriesPlaceTo₂ (φ : X.A ≃+* X.A) (V V' : HPlace k X.L) : Prop :=
  ∀ x y : X.L, φ (algebraMap _ _ x) = algebraMap _ _ y → (x ∈ V.1 ↔ y ∈ V'.1)
def Cu.FixesLabelledPlacesOver (φ : X.A ≃+* X.A) (z : k → k) : Prop :=
  (∀ x : X.L, ∃ y : X.L, φ (algebraMap _ _ x) = algebraMap _ _ y) ∧
  (∀ y : X.L, ∃ x : X.L, φ (algebraMap _ _ x) = algebraMap _ _ y) ∧ (∀ a, φ (X.c a) = X.c (z a)) ∧ ∀ i, X.CarriesPlaceTo₂ φ (X.S i) (X.S i)
def Cu.IsFrobeniusOfExponent₂ (Q : ℕ) (φ : X.A ≃+* X.A) : Prop :=
  X.FixesLabelledPlacesOver φ (· ^ Q) ∧ ∀ x : X.L, {y | ∃ m : ℕ, (⇑φ)^[m] (algebraMap X.L X.A x) = y}.Finite
def Cu.Can (m : ℕ) (ζ : k) (V : HPlace k X.L) : Set X.G :=
  {σ | (∃ W : ValuationSubring X.A, W.comap (algebraMap X.L X.A) = V.1 ∧ ∀ a, σ a ∈ W ↔ a ∈ W) ∧
    ∀ t, IsUnif V t → ∀ y : X.A, y ^ m = algebraMap _ _ t → σ y = X.c ζ * y}
structure TestDatum (l n : ℕ) where
  b : ℕ
  r : ℕ
  Γ : Type
  [gp : Group Γ] [fin : Finite Γ]
  pg : IsPGroup l Γ
  C : Fin n ⊕ Fin r → Set Γ
  H : Subgroup (MulAut Γ × Equiv.Perm (Fin r))
  keep : ∀ h ∈ H, ∀ i, h.1 '' C i = C (Sum.map id h.2 i)
  inn : ∀ γ, (MulAut.conj γ, 1) ∈ H
  ch : H →* Multiplicative (ZMod (l ^ b))
  chI : ∀ γ, ch ⟨_, inn γ⟩ = 1
attribute [instance] TestDatum.gp TestDatum.fin
variable (τ : TestDatum l n)
abbrev MarkedCoverData₂ : Type := (Fin τ.r → HPlace k X.L) × (X.G →* τ.Γ)
def HurwitzSet (ζ : k) : Set (MarkedCoverData₂ X τ) :=
  {m | Function.Injective (Sum.elim X.S m.1) ∧ Function.Surjective m.2 ∧ IsOpen (m.2.ker : Set X.G) ∧
    (∀ V, V ∉ Set.range (Sum.elim X.S m.1) → ∀ σ ∈ X.Can 1 1 V, m.2 σ = 1) ∧
    ∀ i, m.2 '' X.Can (l ^ τ.b) ζ (Sum.elim X.S m.1 i) = τ.C i}
end
end LabelledCurveModuli
end G
end PadicSections
