import Mathlib
import AnabelianGeometry.Foundations.Families.ArtinSchreier.FixedPointSystem
import AnabelianGeometry.Foundations.TraceFormula.PicardTorsion.Statement
import AnabelianGeometry.Foundations.Ordinarity.Frobenius.ModelPowers
import AnabelianGeometry.Foundations.FinitenessOfRationalPoints.DivisorClasses.TorsionWeilPairing
import AnabelianGeometry.Foundations.FinitenessOfRationalPoints.DivisorClasses.AutomorphismsPreserveDegree

noncomputable section

namespace PadicSections
namespace G

open PadicSections.B PadicSections.O

abbrev RatFuncClosure (F : Type) [Field F] : Type := HE.Cl (RatFunc F)

def ConstAutOfAlgEquiv {k Y : Type} [Field k] [Field Y] [Algebra k Y] (a : Y ≃ₐ[k] Y) : ConstantPreservingAut₃ k Y where
  σ := a.toRingEquiv
  keep c := ⟨c, a.commutes c⟩
  keep_symm c := ⟨c, a.symm.commutes c⟩

def IsArtinSchreierFibreAtRationalPoint (p : ℕ) {F : Type} [Field F] [Fintype F] (t₀ : F) {Y : Type} [Field Y]
    [Algebra (AlgebraicClosure F) Y] (z y : Y)
    (κ : ShiftScaleGroup p F →* (Y ≃ₐ[AlgebraicClosure F] Y)) : Prop :=
  IsFunField (AlgebraicClosure F) Y ∧ (∃ g : ℕ, IsGenus (AlgebraicClosure F) Y g) ∧
  y ^ p - y = z ^ (2 * (Fintype.card F - 1)) +
    algebraMap (AlgebraicClosure F) Y (algebraMap F _ t₀) * z ^ (Fintype.card F - 1) ∧
  (∀ a : Y, a ∈ IntermediateField.adjoin (AlgebraicClosure F) ({z, y} : Set Y)) ∧
  ∀ h : ShiftScaleGroup p F,
    κ h z = algebraMap (AlgebraicClosure F) Y (algebraMap F _ (h.2 : F)) * z ∧
    κ h y = y + ((Multiplicative.toAdd h.1).val : Y)

def IsFibreFrobenius {F : Type} [Field F] [Fintype F] {Y : Type} [Field Y]
    [Algebra (AlgebraicClosure F) Y] (z y : Y) (s : ConstantPreservingAut₃ (AlgebraicClosure F) Y) : Prop :=
  (∀ a : AlgebraicClosure F, s.σ (algebraMap _ Y a) = algebraMap _ Y (a ^ Fintype.card F)) ∧
    s.σ z = z ∧ s.σ y = y

def OddCharTwistedFrobeniusFixedPlaces : Prop :=
  ∀ (p : ℕ), p.Prime → p ≠ 2 →
  ∀ (F : Type) [Field F] [Fintype F] [CharP F p], Fintype.card F = p ^ 2 → ∀ t₀ : F,
  ∀ (Y₀ : Type) [Field Y₀] [Algebra (AlgebraicClosure F) Y₀] (z₀ y₀ : Y₀)
    (κ₀ : ShiftScaleGroup p F →* (Y₀ ≃ₐ[AlgebraicClosure F] Y₀)), IsArtinSchreierFibreAtRationalPoint p t₀ z₀ y₀ κ₀ →
  ∀ s : ConstantPreservingAut₃ (AlgebraicClosure F) Y₀, IsFibreFrobenius z₀ y₀ s → ∀ m : ℕ, 1 ≤ m → ∀ h : ShiftScaleGroup p F,
    (∀ x : Y₀, {y | ∃ n : ℕ, (⇑(ConstantPreservingAutPowers.mul (ConstantPreservingAutPowers.pow s m) (ConstAutOfAlgEquiv (κ₀ h⁻¹))).σ)^[n] x = y}.Finite) ∧
    {V : HPlace (AlgebraicClosure F) Y₀ |
      HPlace.push (ConstantPreservingAutPowers.mul (ConstantPreservingAutPowers.pow s m) (ConstAutOfAlgEquiv (κ₀ h⁻¹))) V = V}.Finite ∧
    Nat.card {V : HPlace (AlgebraicClosure F) Y₀ //
      HPlace.push (ConstantPreservingAutPowers.mul (ConstantPreservingAutPowers.pow s m) (ConstAutOfAlgEquiv (κ₀ h⁻¹))) V = V} = QuadraticFixedPointCount p t₀ m h + 1

end G
end PadicSections
