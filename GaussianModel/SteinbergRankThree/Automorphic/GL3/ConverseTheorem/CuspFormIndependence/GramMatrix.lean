import GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.IntervalsDualSums
import GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.CuspFormIndependence.TestPolynomials

noncomputable section
namespace AutomorphicGLn.Converse.Dual
open AutomorphicGLn.Statement Filter Real Polynomial ComplexConjugate Finset

variable {k : Type} [Field k] [NumberField k] (F : Forms k)

def weight (n : Power k) : ℝ := log (ResidueFieldSize n.1) * exp (-deg n)

def coef (σ τ : F.Form) (n : Power k) : ℂ := weight n * (F.seq σ n * conj (F.seq τ n))

open Classical in
def defect (I : Finset (Power k)) (a b : ℝ) (σ τ : F.Form) (φ : ℂ[X]) : ℂ :=
  ∑ n ∈ I, coef F σ τ n * φ.eval (deg n : ℂ) - if σ = τ then ∫ y in a..b, φ.eval (y : ℂ) else 0

def HasRows (S : Finset F.Form) (I : Finset (Power k)) (a b Y r : ℝ) (l : ℕ) : Prop :=
  ∀ σ ∈ S, ∃ A : F.Form → ℝ, ∑ τ ∈ S, A τ ≤ r ∧ ∀ τ ∈ S, 0 ≤ A τ ∧
    ∀ φ : ℂ[X], φ.natDegree ≤ Y → ends a b ^ l ∣ φ → ‖defect F I a b σ τ φ‖ ≤ A τ * mass a b φ

def HasEntries : Prop :=
  ∀ K ≥ 1, ∃ l B : ℕ, ∀ ex, ∀ᶠ Y : ℝ in atTop, ∀ x ∈ Set.Icc (B * log Y) Y, ∀ S : Finset F.Form, ↑S ⊆ F.small K Y →
    HasRows F S (bin k K ex x) x (x + 1 / (4 * K)) Y (1 - (Y ^ B)⁻¹) l

variable {F}

end AutomorphicGLn.Converse.Dual
