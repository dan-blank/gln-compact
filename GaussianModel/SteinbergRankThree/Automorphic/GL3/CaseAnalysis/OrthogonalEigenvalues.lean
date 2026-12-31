import GaussianModel.SteinbergRankThree.Automorphic.GL3.CaseAnalysis.DirichletDensity
import GaussianModel.SteinbergRankThree.Automorphic.GL3.CaseAnalysis.AdamsOperations

namespace SteinbergRankThree.Full.Cases

open Automorphic ComplexConjugate Filter Finset

variable {G : Type} [Group G] [TopologicalSpace G] (frob : ℕ → G) (a : ℕ → ℂ) (η : G → ℂ)

def Small (x : ℕ → ℂ) : Prop := ∀ ε > 0, ∀ᶠ p in large, η (frob p) = 1 → ‖x p‖ ≤ ε * (1 + ‖a p‖)

structure Solves (ω Φ : G → ℂ) (n : ℕ) : Prop where
  char : IsChar 1 η
  cube (g) : η g ^ 3 = 1
  central : IsChar 1 ω
  cover : IsChar n Φ
  pos : 0 < n
  roots : ∀ ε > 0, ∀ᶠ p in large, η (frob p) = 1 → ∃ (κ : Type) (s : Finset κ) (z : κ → ℂ), #s = n ∧ (∀ j > 0, Φ (frob p ^ j) = ∑ i ∈ s, z i ^ (j : ℕ)) ∧
    ∀ i ∈ s, ‖z i‖ = 1 ∧ ‖z i ^ 3 - a p * z i ^ 2 + conj (a p) * ω (frob p) * z i - ω (frob p)‖ ≤ ε * (1 + ‖a p‖)

variable {frob a η} {ω Φ : G → ℂ} {n : ℕ} (h : Solves frob a η ω Φ n)
include h

end SteinbergRankThree.Full.Cases
