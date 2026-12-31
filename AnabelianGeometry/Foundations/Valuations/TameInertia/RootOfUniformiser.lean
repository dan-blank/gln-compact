import Mathlib
import AnabelianGeometry.Foundations.Valuations.DecompositionGroups.Statement
import AnabelianGeometry.Foundations.Valuations.TameInertia.RootsOfUnity
import AnabelianGeometry.Foundations.Valuations.TameInertia.FrobeniusExponent

noncomputable section

namespace PadicSections
namespace G

open B HR OrderBoundAtPoint RamifiedWittVectors FunctionFieldLFunctionRoots EulerProductAndPowerSums

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [CharP K p]

theorem mul_apply_mem_iff₂ {σ τ : HE.GK K} {w : ValuationSubring (HE.Cl K)} (hσ : ∀ b, σ b ∈ w ↔ b ∈ w)
    (hτ : ∀ b, τ b ∈ w ↔ b ∈ w) : ∀ b, (σ * τ) b ∈ w ↔ b ∈ w := by
  intro b
  rw [AlgEquiv.mul_apply, hσ, hτ]

theorem pow_apply_mem_iff {σ : HE.GK K} {w : ValuationSubring (HE.Cl K)} (hσ : ∀ b, σ b ∈ w ↔ b ∈ w) (i : ℕ) :
    ∀ b, (σ ^ i) b ∈ w ↔ b ∈ w := by
  induction i with
  | zero => simp
  | succ i ih => rw [pow_succ]; exact mul_apply_mem_iff₂ ih hσ

theorem pow_apply_eq_self_of_fixed {σ : HE.GK K} {x : HE.Cl K} (h : σ x = x) (i : ℕ) : (σ ^ i) x = x := by
  have hs : σ ∈ MulAction.stabilizer (HE.GK K) x := by
    rw [MulAction.mem_stabilizer_iff, AlgEquiv.smul_def]; exact h
  have := pow_mem hs i
  rwa [MulAction.mem_stabilizer_iff, AlgEquiv.smul_def] at this

end G
end PadicSections
