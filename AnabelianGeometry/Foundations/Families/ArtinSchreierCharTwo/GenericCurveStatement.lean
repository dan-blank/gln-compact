import Mathlib
import AnabelianGeometry.Foundations.Families.ArtinSchreierCharTwo.FixedPointSystem
import AnabelianGeometry.Foundations.Families.ArtinSchreier.GenericCurveStatement

noncomputable section

namespace PadicSections
namespace G

open PadicSections.B PadicSections.O

def IsKloostermanFibre {F : Type} [Field F] [Fintype F] (a₀ : F) {Y : Type} [Field Y]
    [Algebra (AlgebraicClosure F) Y] (z y : Y)
    (κ : ShiftScaleGroup 2 F →* (Y ≃ₐ[AlgebraicClosure F] Y)) : Prop :=
  IsFunField (AlgebraicClosure F) Y ∧ (∃ g : ℕ, IsGenus (AlgebraicClosure F) Y g) ∧ z ≠ 0 ∧
  y ^ 2 + y = z ^ 21 + (algebraMap (AlgebraicClosure F) Y (algebraMap F _ a₀) / z) ^ 21 ∧
  (∀ a : Y, a ∈ IntermediateField.adjoin (AlgebraicClosure F) ({z, y} : Set Y)) ∧
  ∀ h : ShiftScaleGroup 2 F,
    κ h z = algebraMap (AlgebraicClosure F) Y (algebraMap F _ ((h.2 : F) ^ 3)) * z ∧
    κ h y = y + ((Multiplicative.toAdd h.1).val : Y)

def KloostermanFixedPlaces : Prop :=
  ∀ (F : Type) [Field F] [Fintype F] [CharP F 2], Fintype.card F = 64 → ∀ a₀ : F, a₀ ≠ 0 →
  ∀ (Y₀ : Type) [Field Y₀] [Algebra (AlgebraicClosure F) Y₀] (z₀ y₀ : Y₀)
    (κ₀ : ShiftScaleGroup 2 F →* (Y₀ ≃ₐ[AlgebraicClosure F] Y₀)), IsKloostermanFibre a₀ z₀ y₀ κ₀ →
  ∀ s : ConstantPreservingAut₃ (AlgebraicClosure F) Y₀, IsFibreFrobenius z₀ y₀ s → ∀ m : ℕ, 1 ≤ m → ∀ h : ShiftScaleGroup 2 F,
    (∀ x : Y₀, {y | ∃ k : ℕ, (⇑(ConstantPreservingAutPowers.mul (ConstantPreservingAutPowers.pow s m) (ConstAutOfAlgEquiv (κ₀ h⁻¹))).σ)^[k] x = y}.Finite) ∧
    {V : HPlace (AlgebraicClosure F) Y₀ |
      HPlace.push (ConstantPreservingAutPowers.mul (ConstantPreservingAutPowers.pow s m) (ConstAutOfAlgEquiv (κ₀ h⁻¹))) V = V}.Finite ∧
    Nat.card {V : HPlace (AlgebraicClosure F) Y₀ //
      HPlace.push (ConstantPreservingAutPowers.mul (ConstantPreservingAutPowers.pow s m) (ConstAutOfAlgEquiv (κ₀ h⁻¹))) V = V} = KloostermanFixedPointCount a₀ m h + 2

end G
end PadicSections
