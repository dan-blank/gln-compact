import Mathlib
import AnabelianGeometry.Foundations.FundamentalGroups.SectionDatum.CyclotomicField
noncomputable section
open Classical Finset Filter MvPolynomial
namespace PadicSections.G.CyclotomicNodeFunctions
section B
variable {C : Type} [NormedField C]
abbrev BivariatePolynomial (C : Type) [NormedField C] := MvPolynomial (Fin 2) C
abbrev Fn (C : Type) := (Fin 2 → C) → C
def sh (P : BivariatePolynomial C) : BivariatePolynomial C := bind₁ (fun j => X j + 1) P
def rp (r : Fin 2 → ℝ) (k : Fin 2 →₀ ℕ) : ℝ := r 0 ^ k 0 * r 1 ^ k 1
def gn (r : Fin 2 → ℝ) (P : BivariatePolynomial C) : ℝ := ⨆ k, ‖(sh P).coeff k‖ * rp r k
def Sk (C : Type) [NormedField C] (k : Fin 2 →₀ ℕ) : BivariatePolynomial C := (X 0 - 1) ^ k 0 * (X 1 - 1) ^ k 1
def HasCoeffNormBound₂ (P : BivariatePolynomial C) (A : ℝ) : Prop := ∀ k, ‖P.coeff k‖ ≤ A
def IsInOpenUnitSquare (r : Fin 2 → ℝ) : Prop := ∀ j, 0 < r j ∧ r j < 1
def Ind (C : Type) [NormedField C] (r : Fin 2 → ℝ) : Prop :=
  IsInOpenUnitSquare r ∧ ∀ (k k' : Fin 2 →₀ ℕ) (a a' : C), a ≠ 0 → ‖a‖ * rp r k = ‖a'‖ * rp r k' → k = k'
def HasCountableNormRange (C : Type) [NormedField C] : Prop := (Set.range fun x : C => ‖x‖).Countable
def IsRadiusAtLevel (l μ : ℕ) (ρ : ℝ) : Prop := lp l (pp l μ) ≤ ρ ∧ ρ ≤ lp l (pp l (μ + 1))
def ev (P : BivariatePolynomial C) : Fn C := fun T => eval T P
def NewtonBasisPolynomial (t : ℕ → C) (i : ℕ) (j : Fin 2) : BivariatePolynomial C := ∏ s ∈ range i, (X j - MvPolynomial.C (t s))
def Sub (l : ℕ) (h : ℝ) (f : Fn C) : Prop := 0 ≤ h ∧ ∃ K : ℝ, ∀ M : ℕ, IsBoundedPolynomialOnRoots (l ^ M) f (K * (l : ℝ) ^ (h * M))
def IsAsymptoticGaussNorm (l : ℕ) (r : Fin 2 → ℝ) (f : Fn C) (t : ℝ) : Prop := ∀ (h K : ℝ) (P : ℕ → BivariatePolynomial C), h < 1 →
  (∀ᶠ M : ℕ in atTop, HasCoeffNormBound₂ (P M) (K * (l : ℝ) ^ (h * M)) ∧ ∀ T, (∀ j, T j ^ l ^ M = 1) → f T = ev (P M) T) →
  Tendsto (fun M => gn r (P M)) atTop (nhds t)
def gz (l : ℕ) (r : Fin 2 → ℝ) (f : Fn C) : ℝ := Classical.epsilon (IsAsymptoticGaussNorm l r f)
def IsIsotypicUnderTorsion (l n : ℕ) (y : Fin 2 → ℤ) (f : Fn C) : Prop :=
  ∀ T z : Fin 2 → C, IsPrimePowerTorsionFamily l T → (∀ j, z j ^ l ^ n = 1) → f (T * z) = z 0 ^ y 0 * z 1 ^ y 1 * f T
def Iso (σ : C →+* C) : Prop := ∀ x, ‖σ x‖ = ‖x‖
end B
variable {l : ℕ} [Fact l.Prime] {C : Type} [NormedField C]
def zp (z : C) (c : ℤ_[l]) : C := if h : ∃ M, z ^ l ^ M = 1 then z ^ c.appr (Nat.find h) else 1
def PadicMonomialFunction (κ : Fin 2 → ℤ_[l]) : Fn C := fun T => zp (T 0) (κ 0) * zp (T 1) (κ 1)
def IsNearlyFixedQuotient (r : Fin 2 → ℝ) (σ : C →+* C) (κ : Fin 2 → ℤ_[l]) (ρ : ℝ) (A B : Fn C) : Prop :=
  gz l r (fun T => PadicMonomialFunction κ T * σ (A T) * B T - A T * σ (B T)) ≤ ρ * gz l r A * gz l r B
def HasPositiveAsymptoticNorm (l : ℕ) (r : Fin 2 → ℝ) (A : Fn C) : Prop := Sub l 0 A ∧ 0 < gz l r A
def K0 (E : Cy l C) : Prop := ∀ r, Ind C r → ∀ (A B : Fn C) (j : Fin 2) (N : ℕ) (ρ : ℝ), HasPositiveAsymptoticNorm l r A → HasPositiveAsymptoticNorm l r B →
  (l : ℝ)⁻¹ ≤ ρ → ρ < 1 → (∀ i, r i ^ l ^ N ≤ ρ * r i) → ∃ x : C, ∀ (σ : C →+* C) (κ : Fin 2 → ℤ_[l]) (w : ℤ),
    Iso σ → σ (E.ε N) = E.ε N → (l : ℤ_[l]) ∣ κ j - w → IsNearlyFixedQuotient r σ κ ρ A B → ‖σ x - x + w‖ ≤ ρ / r j
def Chi (𝒜 : Act l C) (χ : 𝒜.G → ℤ_[l]) : Prop := ∀ g (z : C) (M : ℕ), z ^ l ^ M = 1 → 𝒜.σ g z = zp z (χ g)
def TateNotNearlyCoboundary (𝒜 : Act l C) (χ : 𝒜.G → ℤ_[l]) (S : Set 𝒜.G) : Prop := ∀ ρ : ℝ, ρ < 1 → ∃ n₀, ∀ n ≥ n₀, ∀ x : C,
  ∃ g ∈ S, ∃ w : ℤ, (l : ℤ_[l]) ^ (n + 1) ∣ χ g - 1 - (l : ℤ_[l]) ^ n * w ∧ ρ < ‖𝒜.σ g x - x - w‖
def Far (l : ℕ) (C : Type) [NormedField C] (k : ℕ) (P : (Fin 2 → ℝ) → Prop) : Prop :=
  ∃ μ₀, ∀ μ ≥ μ₀, ∀ r, Ind C r → IsRadiusAtLevel l μ (r 0) → IsRadiusAtLevel l (μ + k) (r 1) → P r
def K1 (_E : Cy l C) : Prop := ∀ (𝒜 : Act l C) χ S, Chi 𝒜 χ → TateNotNearlyCoboundary 𝒜 χ S → ∀ (ρ : ℝ) (r₀ k : ℕ), ρ < 1 →
  Far l C k fun r => ∀ (A B : Fn C) (y y' : Fin 2 → ℤ), HasPositiveAsymptoticNorm l r A → HasPositiveAsymptoticNorm l r B → IsIsotypicUnderTorsion l r₀ y A → IsIsotypicUnderTorsion l r₀ y' B →
    (∀ g ∈ S, IsNearlyFixedQuotient r (𝒜.σ g) (0 : Fin 2 → ℤ_[l]) ρ A B) → ∀ j, (l : ℤ) ^ r₀ ∣ y j - y' j
def IsNonCoboundaryKummerDatum (𝒜 : Act l C) (χ : 𝒜.G → ℤ_[l]) (S : Set 𝒜.G) (κ : 𝒜.G → Fin 2 → ℤ_[l]) : Prop := ∃ r₀ : ℕ,
  TateNotNearlyCoboundary 𝒜 χ {g | g ∈ S ∧ ∀ j, (l : ℤ_[l]) ^ r₀ ∣ κ g j} ∧
  ∀ z : Fin 2 → ℤ, ∃ g ∈ S, ∃ j, ¬ (l : ℤ_[l]) ^ r₀ ∣ κ g j - z j * (1 - χ g)
def K2 (_E : Cy l C) : Prop := ∀ (𝒜 : Act l C) χ S κ, Chi 𝒜 χ → IsNonCoboundaryKummerDatum 𝒜 χ S κ → ∀ (ρ : ℝ) (k : ℕ), ρ < 1 →
  Far l C k fun r => ∀ A B : Fn C, HasPositiveAsymptoticNorm l r A → HasPositiveAsymptoticNorm l r B → ∃ g ∈ S, ¬ IsNearlyFixedQuotient r (𝒜.σ g) (κ g) ρ A B
def Act.df (𝒜 : Act l C) (g : 𝒜.G) (f : Fn C) : Fn C := fun T => 𝒜.ψ g T * 𝒜.σ g (f T) - f T
def HasNoNearlyInvariantFunction (𝒜 : Act l C) : Prop := ∀ (ρ : ℝ) (k : ℕ), ρ < 1 → 1 ≤ k →
  Far l C k fun r => ∀ f, HasPositiveAsymptoticNorm l r f → ∃ g, ρ * gz l r f < gz l r (𝒜.df g f)
def Cy.N (E : Cy l C) (m i : ℕ) (j : Fin 2) : BivariatePolynomial C := NewtonBasisPolynomial (fun s => E.ε m ^ s) i j
def Up (E : Cy l C) (V : Fn C) (θ e : ℝ) : Prop := ∃ ε > (0 : ℝ), ∀ m x y : ℕ, x < l ^ m → y < l ^ m →
  |x / (l : ℝ) ^ m - θ| < ε → (x + y) / (l : ℝ) ^ m - 1 < ε → ‖V (E.nd m x y)‖ ≤ e
def IsSlopeIntervalHypothesis (E : Cy l C) (V : Fn C) (t θ θ' M : ℝ) (k : ℕ) : Prop := 0 < θ ∧ θ < θ' ∧ θ' < 1 ∧ 0 < M ∧
  (∀ a D : ℕ, θ ≠ D / (l : ℝ) ^ a ∧ θ' ≠ D / (l : ℝ) ^ a) ∧ Up E V θ (M * lp l (-(k * θ))) ∧ Up E V θ' (M * lp l (-(k * θ'))) ∧
  ∃ a : ℕ, (∀ D : ℕ, D / (l : ℝ) ^ a < θ ∨ θ' < D / (l : ℝ) ^ a) ∧ t ≤ M * lp l (pp l (a + 1) - k * θ)
def TT (E : Cy l C) : Prop := HasCountableNormRange C → ∀ (𝒜 : Act l C) V t θ θ' M k, HasNoNearlyInvariantFunction 𝒜 → 1 ≤ k → IsOrderOneVanishingBelowLine E V → 𝒜.MovesWithinBound V t → IsSlopeIntervalHypothesis E V t θ θ' M k →
  ∀ M' > M, ∃ ε > (0 : ℝ), ∀ m x y : ℕ, x < l ^ m → y < l ^ m → (x + y) / (l : ℝ) ^ m - 1 < ε →
    θ ≤ 1 - y / (l : ℝ) ^ m → x / (l : ℝ) ^ m ≤ θ' → ‖V (E.nd m x y)‖ ≤ M' * lp l (-(k * x / (l : ℝ) ^ m))
def IsIndexBoundHypothesis (E : Cy l C) (V : Fn C) (B δ : ℝ) (p a : ℕ) : Prop := ∃ (k I y y' b : ℕ) (U : ℝ), p < a ∧ I < l ^ a ∧ l ^ (p + 1) ∣ I ∧
  y < l ^ k ∧ y' < l ^ k ∧
  max (B * lp l δ) (U * lp l ((p - 1) * (l : ℝ) ^ p / (8 * (l : ℝ) ^ a))) <
    ‖V (E.nd (a + k) (I * l ^ k + y) ((l ^ a - 1 - I) * l ^ k + y'))‖ ∧
  ∀ k' x x', x ≤ l ^ k' * ((I + l ^ p) * l ^ k + y) → x' ≤ l ^ k' * ((l ^ a - 1 - I) * l ^ k + y') →
    x + x' < l ^ (a + k + k') + l ^ (a + k + k' - b) → b ≤ a + k + k' → ‖V (E.nd (a + k + k') x x')‖ ≤ U
def D8 (E : Cy l C) : Prop := HasCountableNormRange C → ∀ (𝒜 : Act l C) V t B δ e α ω, HasNoNearlyInvariantFunction 𝒜 → 𝒜.MovesWithinBound V t → NearSupremumData E V B δ e α 0 ω → α ≠ 0 →
  t ≤ B * lp l (2 * δ) → ∃ p ≥ 2, ∃ a₀, ∀ a ≥ a₀, IsIndexBoundHypothesis E V B δ p a
end PadicSections.G.CyclotomicNodeFunctions
