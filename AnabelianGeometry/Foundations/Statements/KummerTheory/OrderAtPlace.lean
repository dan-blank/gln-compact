import AnabelianGeometry.Foundations.Statements.Places.SmallerCurve
import AnabelianGeometry.Foundations.Statements.Correspondences.SingleClosure
import Mathlib.GroupTheory.Nilpotent
import Mathlib.Topology.Algebra.Group.Basic
import AnabelianGeometry.Foundations.ProfiniteGroups.ProLGroups.Defs
import Mathlib.NumberTheory.Padics.PadicIntegers
import AnabelianGeometry.Foundations.Statements.KummerTheory.LocalCharacters

namespace PadicSections
namespace G
namespace AffineCurveCorrespondences

open B HR OrderBoundAtPoint RamifiedWittVectors FunctionFieldLFunctionRoots EulerProductAndPowerSums

variable {K : Type} [Field K] (p l : ℕ) [Fact p.Prime] [Fact l.Prime] [CharP K p] (X Y : Cv K) (C : Subgroup (HE.GK K × HE.GK K))
def Og (w : ValuationSubring (HE.Cl K)) (u : HE.Cl K) (n : ℤ) : Prop := ∃ t, IsUniformiserOfSubfield (ConstantFieldCompositum₄ p X) w t ∧ w.valuation u = w.valuation t ^ n
def HasKummerOrderAt (w : ValuationSubring (HE.Cl K)) (f : HE.Cl K) (κ : ℤ_[l]) : Prop := ∃ t, IsUniformiserOfSubfield (ConstantFieldCompositum₄ p X) w t ∧ ∀ (e : ℕ) (φ ψ : HE.Cl K), φ ^ l ^ e = f → ψ ^ l ^ e = t →
  ∀ q ∈ C, HE.InertAt q.1 w → q.2 φ * ψ ^ κ.appr e = φ * q.1 ψ ^ κ.appr e
def IsGeometricUnitOnCurve (f : HE.Cl K) : Prop := f ∈ ConstantFieldCompositum₄ p Y ∧ f ≠ 0 ∧ ∀ v, Gd Y.F Y.S v → v.valuation f = 1
def KummerCharactersAgreeLAdicPower (f u : HE.Cl K) (κ : ℤ_[l]) : Prop := ∀ e, KummerCharactersAgreeUpToPower p l C e f u (κ.appr e)
def InP (κ : ℤ_[l]) : Prop := ∀ e : ℕ, ∃ i : ℕ, (l : ℤ_[l]) ^ e ∣ κ - (p : ℤ_[l]) ^ i
def IsTripodCoordinate (a : ℕ) (y : HE.Cl K) : Prop := Y.F.toSubfield = SubfieldWithFiniteConstants p {y} a ∧ ∀ v, v ≠ ⊤ → (Gd Y.F Y.S v ↔ v.valuation y = 1 ∧ v.valuation (y - 1) = 1)
end AffineCurveCorrespondences
end G
end PadicSections
