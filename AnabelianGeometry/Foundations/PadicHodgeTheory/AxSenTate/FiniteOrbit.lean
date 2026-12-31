import Mathlib
import AnabelianGeometry.Foundations.FundamentalGroups.SectionDatum.Tripod
import AnabelianGeometry.Foundations.FundamentalGroups.SectionDatum.OrbitSums
noncomputable section
open Classical Polynomial
namespace PadicSections.G.FixedCoefficientsMem

open PadicSections.G.SectionDatumSenTheory

variable {l : ℕ} [Fact l.Prime]

theorem closed_k (k : FinitePadicSubfield l) : IsClosed (k.1 : Set ℂ_[l]) := by
  let S : Submodule ℚ_[l] ℂ_[l] := k.1.toSubalgebra.toSubmodule
  haveI : FiniteDimensional ℚ_[l] S := k.2
  exact (S.complete_of_finiteDimensional).isClosed

theorem mem_of_fixed (hAx : PadicSections.G.SectionDatumSenTheory.AxLemma₄) (k : FinitePadicSubfield l) (x : ℂ_[l]) (hx : ∀ σ, IsIsometryFixingField k σ → σ x = x) : x ∈ k.1 := by
  obtain ⟨c, hc⟩ := hAx l
  have halg : Algebra.IsAlgebraic ℚ_[l] k.1 := by have := k.2; infer_instance
  suffices hcl : x ∈ closure (k.1 : Set ℂ_[l]) by rwa [(closed_k k).closure_eq] at hcl
  rw [Metric.mem_closure_iff]
  intro ε hε
  have hΔ : 0 < ε / (2 * (|c| + 1)) := by positivity
  obtain ⟨y, hy, hxy⟩ := hc k.1 halg x _ hΔ (fun σ hσ hf => by
    rw [hx σ ⟨hσ, hf⟩, sub_self, norm_zero]; exact hΔ.le)
  refine ⟨y, hy, ?_⟩
  rw [dist_eq_norm]
  have h1 : c * (ε / (2 * (|c| + 1))) ≤ |c| * (ε / (2 * (|c| + 1))) :=
    mul_le_mul_of_nonneg_right (le_abs_self c) hΔ.le
  have h2 : |c| * (ε / (2 * (|c| + 1))) < ε := by
    rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
    nlinarith [abs_nonneg c]
  linarith
