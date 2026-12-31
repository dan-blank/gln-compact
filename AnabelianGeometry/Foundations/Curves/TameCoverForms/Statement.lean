import Mathlib
import AnabelianGeometry.Foundations.Statements.NonIsotrivialCurves.EigenfunctionDivisors
import AnabelianGeometry.Foundations.Statements.CurvesAndJacobians.BicanonicalFunctionals
import AnabelianGeometry.Foundations.Statements.CurvesAndJacobians.Part18
import AnabelianGeometry.Foundations.Statements.CurvesAndJacobians.AlgebraicBaseChange
import AnabelianGeometry.Foundations.Statements.CurvesAndJacobians.CurveAutomorphisms

noncomputable section
open Classical
namespace PadicSections.G.Mv
open PadicSections.G.ThetaVarieties

def RaX : Prop :=
  ∀ (p : ℕ) (k Ω : Type) [Field k] [Field Ω] [Algebra k Ω], p.Prime → IsUniversalDomain p k k Ω →
  ∀ C C' : Cv k Ω, C.IsCurveModel → C'.IsCurveModel → ∀ P : C'.CurvePlace₂, C'.IsGenericPointOver (k0 k k Ω) P →
  ∀ (G : Type) [Group G] [Fintype G] (ρ : G →* (C.F ≃ₐ[Ω] C.F)) (ρ' : G →* (C'.F ≃ₐ[Ω] C'.F))
    (ε : G → ℤ), ¬ p ∣ Fintype.card G → (∀ g, ρ g ∈ RationalAutomorphisms k C) → (∀ g, ρ' g ∈ RationalAutomorphisms k C') →
  ∀ X : C.Dv, Cor k C P ρ ρ' ε X →
    ∃ X'' : C.Dv, X'' - X ∈ B.Prin Ω C.F ∧ IsPointFieldDegreeZeroDivisor k C P X'' ∧ Cor k C P ρ ρ' ε X''

def GenericPlaceOverFrobeniusTwist : Prop :=
  ∀ (p : ℕ) (k Ω : Type) [Field k] [Field Ω] [Algebra k Ω], p.Prime → IsUniversalDomain p k k Ω →
  ∀ C C₁ : Cv k Ω, C.IsCurveModel → C₁.IsCurveModel → ∀ (i : ℕ) (j : C.F →ₐ[Ω] C₁.F), IsFrobeniusTwistMap k p i C C₁ j →
  ∀ (P : C.CurvePlace₂) (P₁ : C₁.CurvePlace₂), C.IsGenericPointOver (k0 k k Ω) P → und j P₁ = P → C₁.IsGenericPointOver (k0 k k Ω) P₁

end PadicSections.G.Mv
