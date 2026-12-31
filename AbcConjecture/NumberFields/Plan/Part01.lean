import AbcConjecture.NumberFields.LiouvilleRule.Defs
import AbcConjecture.NumberFields.Calculus.Defs
import AbcConjecture.NumberFields.UniformInequality.ExplicitBounds

namespace AbcNumberFields.E
open UniformInequality
def hgF (F : ℕ → ℕ) (k : ℕ) : ℕ := (10 ^ 4 * k ^ 8 * (F (1000 * k ^ 8) + 1)) ^ 2
end AbcNumberFields.E

open scoped NNReal BigOperators
noncomputable section
namespace AbcNumberFields.E
open AbcFoundations AbcFoundations.Heights MvPolynomial UniformInequality
open AbcFoundations.WittJets (LatticeWord Scale)

structure ValQ (T : Template) (Q : ℕ) (J : ℝ) (q : ℕ) (y : T.V → T.ι → ℤ) (e : T.V → T.ι → ℕ) : Prop where
  zero : y T.o = 0
  adm : ∀ v l, e v l * Real.log q ≤ (T.τ l - 1 / T.k) * J ∧ Q * (lp (y v l) - e v l * Real.log q) ≤ J
  small : ∀ v ∈ T.small, e v = 0
  wt : ∀ r ∈ T.rules, ∀ l, r.ω l = T.τ l ∨ r.ω l = 0 ∧ y r.z l = 0
  plc : ∀ r ∈ T.rules, (∀ f ∈ r.pl, 0 < y r.z f.ϖ ∧ ¬ (q : ℤ) ∣ y r.z f.ϖ ∧
      2 * lp (y r.z f.ϖ) ≤ (T.τ f.ϖ - 1 / T.k) * J) ∧
    r.pl.Pairwise fun f f' => IsCoprime (y r.z f.ϖ) (y r.z f'.ϖ)
def Reps {α : Type} (q : ℕ) (m : ℤ) (y : α → ℤ) (e : α → ℕ) (y' : α → ℤ) : Prop :=
  ∀ l, (q : ℤ) ^ e l * y' l ≡ y l [ZMOD m]

def RulesFor (T : Template) (len : LatticeWord (Letter T.ι T.V) → LatticeWord (Letter T.ι T.V) → ℝ) (dp : T.V → T.ι → ℝ) (e : ℝ) : Prop :=
  ∀ r ∈ T.rules, ((r.pl.map fun f => dp r.z f.ϖ * f.g).sum - r.γ) * len r.S (r.K T.o) ≤
    (r.pl.map fun f => dp r.z f.ϖ * f.g * (len r.S f.P + len r.S (.atom (.t r.z {f.ϖ} r.θ)))).sum + e

def CalcQ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k J₀ Q : ℕ) : Prop :=
  ∀ (J : ℝ) (pl : ℕ → φ → ι) (w : ℕ → φ → ℤ) (g : ℕ → φ → ℕ) (τ : ι → ℝ) (γ : ℕ → ℝ) (M : ℤ), J₀ ≤ J →
    (∀ l, 0 ≤ τ l ∧ τ l ≤ 1 / 4) →
    (∀ j < s, (∀ f, g j f ≤ k ∧ 0 < w j f ∧ w j f ∣ M ∧ lp (w j f) ≤ J / 4) ∧
      Pairwise (fun f f' => IsCoprime (w j f) (w j f')) ∧ 0 ≤ γ j ∧ γ j + 1 / k ≤ ∑ f, g j f * (lp (w j f) / J)) →
    M ≠ 0 → lp M ≤ k * J → ∃ q : ℕ, q.Prime ∧ ¬ (q : ℤ) ∣ M ∧ (q : ℝ) ≤ 2 * J ^ 10 ∧
    ∀ (y : ι → ℤ) (e : ι → ℕ) (ρ : κ → MvPolynomial ι ℤ),
      (∀ l, e l * Real.log q ≤ τ l * J ∧ Q * (lp (y l) - e l * Real.log q) ≤ J) →
      (∀ i, Slow k Q J (ρ i) ∧ aeval (fun l => (y l : ℚ) / (q : ℚ) ^ e l) (ρ i) = 0) →
      (∀ j < s, ∀ f, y (pl j f) = w j f) →
      ∃ (p : ℕ) (_ : Fact p.Prime), ¬ (p : ℤ) ∣ q * M ∧ k < p ∧
        ∀ z, Reps q ((p : ℤ) ^ n) y e z → BlockC.CalculusConclusionAtPrime n s k p z ρ (fun j f => X (pl j f)) g τ γ
def CalcQWith (F : ℕ → ℕ) : Prop :=
  ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ), Fintype.card ι ≤ k → Fintype.card κ ≤ k →
    Fintype.card φ ≤ k → 0 < n → n ≤ k → s ≤ k → CalcQ ι κ φ n s k (F k) (F k)
def Homog : Prop := ∀ F : ℕ → ℕ, CalcQWith F → CalcWith (hgF F)
end AbcNumberFields.E
