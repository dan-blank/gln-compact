import Mathlib

noncomputable section
namespace GaussianFoundations.Motives
open NumberField Polynomial Filter Asymptotics

abbrev Qbar := AlgebraicClosure ℚ

abbrev GalQ := Qbar ≃ₐ[ℚ] Qbar

def IsFrobenius (p : ℕ) (σ : GalQ) : Prop := ∃ 𝔭 : Ideal (𝓞 Qbar), 𝔭.IsPrime ∧ (p : 𝓞 Qbar) ∈ 𝔭 ∧ ∀ x, σ • x - x ^ p ∈ 𝔭

def InInertia (p : ℕ) (σ : GalQ) : Prop := ∃ 𝔭 : Ideal (𝓞 Qbar), 𝔭.IsPrime ∧ (p : 𝓞 Qbar) ∈ 𝔭 ∧ ∀ x, σ • x - x ∈ 𝔭

def inertia (p : ℕ) : Subgroup GalQ := (Subgroup.closure {σ | InInertia p σ}).topologicalClosure

variable {ℓ r : ℕ} [Fact ℓ.Prime]

structure IsPureAt (ρ : GalQ →ₜ* Matrix (Fin r) (Fin r) ℚ_[ℓ]) (β : ℝ) (p : ℕ) (χ : ℤ[X]) : Prop where
  prime : p.Prime
  unramified {σ} : InInertia p σ → ρ σ = 1
  charpoly {σ} : IsFrobenius p σ → (ρ σ).charpoly = χ.map (Int.castRingHom _)
  norm_root : ∀ z ∈ χ.aroots ℂ, ‖z‖ = (p : ℝ) ^ β

variable (ℓ r) in
structure System where
  ρ : GalQ →ₜ* Matrix (Fin r) (Fin r) ℚ_[ℓ]
  β : ℝ
  χ : ℕ → ℤ[X]
  pure : ∀ᶠ p in atTop, p.Prime → IsPureAt ρ β p (χ p)

def Sparse (s : Set ℕ) : Prop := ∀ ε > (0 : ℝ), (fun x : ℕ => ((s ∩ Set.Iic x).ncard : ℝ)) =O[atTop] fun x => (x : ℝ) ^ ε

def IsRationalCharacter {G : Type*} [Group G] [TopologicalSpace G] (φ : G → ℂ) : Prop :=
  φ ∈ Submodule.span ℚ {χ : G → ℂ | ∃ (n : ℕ) (π : G →ₜ* Matrix (Fin n) (Fin n) ℂ), χ = fun g => (π g).trace}

namespace System
variable (S : System ℓ r)

abbrev Good (p : ℕ) : Prop := IsPureAt S.ρ S.β p (S.χ p)

def angles (p : ℕ) : Multiset ℂ := ((S.χ p).aroots ℂ).map (· / (((p : ℝ) ^ S.β : ℝ) : ℂ))

def trace (p k : ℕ) : ℂ := ((S.angles p).map (· ^ k)).sum

end System
end GaussianFoundations.Motives
