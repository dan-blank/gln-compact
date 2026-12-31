import Mathlib
noncomputable section
open Classical Matrix
namespace PadicSections.G.Sk
abbrev G (K : Type) [Field K] := GL (Fin 2) K
section W
variable {K : Type} [Field K]
def mk (A : Matrix (Fin 2) (Fin 2) K) : G K := if h : A.det ≠ 0 then GeneralLinearGroup.mkOfDetNeZero A h else 1
def an (y : Kˣ) : G K := mk !![y, 0; 0, 1]
def nb (b : K) : G K := mk !![1, b; 0, 1]
def HasEntryOrders (ν : AbsoluteValue K ℝ) (q : ℕ) (n i j : ℤ) (A : Matrix (Fin 2) (Fin 2) K) : Prop :=
  ν (A 0 0) ≤ (q : ℝ) ^ (-n) ∧ ν (A 0 1) ≤ (q : ℝ) ^ (-i) ∧ ν (A 1 0) ≤ (q : ℝ) ^ (-j) ∧ ν (A 1 1) ≤ (q : ℝ) ^ (-n)
end W
structure KirillovModel₂ (K X : Type) [Field K] [NormedAddCommGroup X] [InnerProductSpace ℂ X] where
  ν : AbsoluteValue K ℝ
  q : ℕ
  ϖ : Kˣ
  ψ : AddChar K ℂ
  ρ : G K →* (X ≃ₗᵢ[ℂ] X)
  la : X →ₗ[ℂ] ℂ
  ω : Kˣ →* ℂˣ
  lf : IsNonarchimedean ν ∧ 1 < q ∧ ν ϖ = (q : ℝ)⁻¹ ∧ (∀ y : Kˣ, ∃ n : ℤ, ν y = (q : ℝ) ^ n) ∧
    ∃ R : Finset K, R.card = q ∧ (∀ r ∈ R, ν r ≤ 1) ∧ ∀ b, ν b ≤ 1 → ∃! r, r ∈ R ∧ ν (b - r) < 1
  ps : ψ ≠ 1 ∧ ∃ ε > (0 : ℝ), ∀ b, ν b < ε → ψ b = 1
  sm : (∀ x, ∃ n : ℕ, ∀ g : G K, HasEntryOrders ν q n n n (g.1 - 1) → ρ g x = x) ∧ ∀ n : ℕ, ∃ T : Finset X, ∀ x,
    (∀ g : G K, HasEntryOrders ν q (n + 1) (n + 1) (n + 1) (g.1 - 1) → ρ g x = x) → x ∈ Submodule.span ℂ (T : Set X)
  si : la ≠ 0 ∧ ∀ x ≠ (0 : X), Submodule.span ℂ (Set.range fun g => ρ g x) = ⊤
  wh : ∀ x, (∀ b, la (ρ (nb b) x) = ψ b * la x) ∧ ((∀ y, la (ρ (an y) x) = 0) → x = 0) ∧ ∀ z : Kˣ, ρ (mk ((z : K) • 1)) x = (ω z : ℂ) • x
section D
variable {K X : Type} [Field K] [NormedAddCommGroup X] [InnerProductSpace ℂ X] (P : KirillovModel₂ K X)
def KirillovModel₂.c (x : X) (y : Kˣ) : ℂ := P.la (P.ρ (an y) x)
def KirillovModel₂.H (n i j : ℤ) (u : G K) : Prop := u.1.det = 1 ∧ HasEntryOrders P.ν P.q n i j (u.1 - 1)
end D
end PadicSections.G.Sk
