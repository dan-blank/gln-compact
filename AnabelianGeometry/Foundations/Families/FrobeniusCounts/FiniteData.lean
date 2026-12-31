import Mathlib
noncomputable section
open Classical
namespace PadicSections.G.FrobeniusCount
structure ColouredFiniteLevelData (W : Type) where
  Q : ℝ
  B : Type
  [ag : AddCommGroup B]
  Pt : ℕ → Type
  nm : ∀ i, Pt i → B
  col : W → AddChar B ℂ
  κ : B
attribute [instance] ColouredFiniteLevelData.ag
variable {W : Type} {n r : ℕ}
structure FrobeniusPointsOverGroup where
  Y : Type
  F : Y → Y
  B : Type
  [ag : AddCommGroup B]
  S : AddMonoid.End B
  a : Y → B
attribute [instance] FrobeniusPointsOverGroup.ag
namespace FrobeniusPointsOverGroup
variable (O : FrobeniusPointsOverGroup)
def FrobeniusFixedSubgroup (m : ℕ) : AddSubgroup O.B := AddMonoidHom.eqLocus (O.S ^ m : AddMonoid.End O.B) (AddMonoidHom.id _)
def H : Prop := ∀ i : Fin 4, {x | {z : Fin 4 → O.Y | z i = x ∧ O.a (z 0) + O.a (z 1) = O.a (z 2) + O.a (z 3) ∧
  ¬ (z 0 = z 2 ∧ z 1 = z 3) ∧ ¬ (z 0 = z 3 ∧ z 1 = z 2)}.Infinite}.Finite
end FrobeniusPointsOverGroup
end PadicSections.G.FrobeniusCount
namespace PadicSections.G.FrobeniusCount
open MeasureTheory Filter
namespace FrobeniusPointsOverGroup
variable (O : FrobeniusPointsOverGroup) (e : AddMonoid.End O.B)
def CharactersTrivialOnKernel (m : ℕ) : Set (AddChar (O.FrobeniusFixedSubgroup m) ℂ) := {ψ | ∀ x, e x.1 = 0 → ψ x = 1}
def E {W : Type} (col : ∀ m, W → AddChar (O.FrobeniusFixedSubgroup m) ℂ) (m : ℕ) (f : AddChar (O.FrobeniusFixedSubgroup m) ℂ → ℂ) : ℂ :=
  ((O.CharactersTrivialOnKernel e m).ncard : ℂ)⁻¹ * ∑ᶠ ψ ∈ O.CharactersTrivialOnKernel e m, if ∃ w, ψ * col m w = 1 then 0 else f ψ
end FrobeniusPointsOverGroup
end PadicSections.G.FrobeniusCount
