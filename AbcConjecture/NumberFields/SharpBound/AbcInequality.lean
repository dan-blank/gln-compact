import AbcConjecture.NumberFields.Elimination.Bounds
import AbcConjecture.NumberFields.Foundations.LiouvilleRule
import AbcConjecture.NumberFields.Foundations.Statement

open MvPolynomial
open scoped BigOperators
noncomputable section
namespace AbcNumberFields.Sharp
open AbcFoundations.WittJets.WittPolynomials
open AbcFoundations.JetTheory (Kb)

abbrev Unknown (r : ℕ) : Type := Fin 2 ⊕ Fin 3 ⊕ Fin 3 × Fin r
abbrev Place (r : ℕ) : Type := Fin 3 × Fin r ⊕ Fin 2

def form (r : ℕ) : Fin 3 → MvPolynomial (Unknown r) ℤ := ![X (.inl 0), X (.inl 1), X (.inl 0) + X (.inl 1)]
def relation (r : ℕ) (v : Fin 3) : MvPolynomial (Unknown r) ℤ :=
  form r v - X (.inr (.inl v)) * ∏ e : Fin r, X (.inr (.inr (v, e))) ^ ((e : ℕ) + 1)
def place (r : ℕ) : ℕ → Place r → MvPolynomial (Unknown r) ℤ
  | 0, .inl x => X (.inr (.inr x))
  | _ + 1, .inr i => form r i.succ
  | _, _ => 1
def exponent (r m D κ : ℕ) : ℕ → Place r → ℕ
  | 0, .inl x => (x.2 : ℕ) * D - 4 * (m + 1) ^ 2 * ((x.2 : ℕ) + 1)
  | _ + 1, .inr _ => 3 * κ + 2
  | _, _ => 0
def stageSize {r : ℕ} (D N κ : ℕ) (τ : Unknown r → ℝ) : ℕ → ℝ
  | 0 => (τ (.inl 0) + τ (.inl 1)) * D + ((N : ℝ) - 2 * D) / 4
  | _ + 1 => (2 * κ + 1) / 2
def dataSize (r N κ : ℕ) : ℕ := (r + 2) ^ 3 * (N + 1) + 4 * κ + 2

section Prime
variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (r m : ℕ)
def sharpClass (D N : ℕ) : Submodule K (O K (constDepth 2 (m + 1))) :=
  weightedDegreeLE p _ K 1 N ⊓ (⨅ i : Fin 2, weightedDegreeLE p _ K (towerIndicator {i}) ((N : ℝ) - D)) ⊓
    ⨅ (v : Fin 3) (e : ℕ) (_ : 1 ≤ e) (_ : e ≤ r), valGe p K m v e (((e : ℝ) - 1) * D - (e + m + 1) * (4 * m + 3))
def polyInUnknowns : O K (constDepth 2 (m + 1)) →ₐ[K] O K fun _ : Unknown r => m + 1 :=
  ev K _ fun i => uni p (fun _ : Unknown r => m + 1) K (.inl i)
def relationPoint : Pt p (Fin 3) (O K fun _ : Unknown r => m + 1) :=
  fun v => aeval (uni p (fun _ : Unknown r => m + 1) K) (relation r v)
def killed (D N κ k : ℕ) (τ : Unknown r → ℝ) : ℕ → Submodule K (O K fun _ : Unknown r => m + 1) :=
  null p K (m + 1) k (relationPoint p K r m) τ (stageSize D N κ τ)
    fun j f => bar p _ _ (MvPolynomial.map (Int.castRingHom K) (place r j f)) ^ exponent r m D κ j f
end Prime

def Certificate (r m D N κ : ℕ) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], r < p → κ < p → ∃ (h : MvPolynomial (Fin 2) (Kb p)) (δ : ℕ), h ≠ 0 ∧ h.IsHomogeneous δ ∧
    δ ≤ κ ∧ bar p _ (Kb p) h ∈ sharpClass p (Kb p) r m D N * weightedDegreeLE p _ (Kb p) 1 δ

def FirstStage : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (r m D N κ k : ℕ) (τ : Unknown r → ℝ), 1 ≤ m →
  2 * D ≤ N → dataSize r N κ ≤ k → (∀ l, 0 ≤ τ l ∧ τ l ≤ 1 / 4) → ∀ P ∈ sharpClass p K r m D N,
    polyInUnknowns p K r m P ∈ killed p K r m D N κ k τ 1

def Gap (j r m D N : ℕ) : Prop := (N + 12 * (m + 1) ^ 2 + 1) * (j * r) + 6 * j * D ≤ r * D + 2 * D * (j * r)

end AbcNumberFields.Sharp
