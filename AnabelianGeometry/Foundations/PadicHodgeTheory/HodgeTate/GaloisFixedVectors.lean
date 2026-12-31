import Mathlib
import AnabelianGeometry.Foundations.PadicHodgeTheory.PeriodRing.Statements

noncomputable section
open Classical Matrix

namespace PadicSections.G.GaloisFixedVectors
open PadicSections.G.SectionDatumSenTheory PadicSections.G.HilbertFormsHodgeTate

variable {l : ℕ} [Fact l.Prime]

theorem fix_mem (hAx : AxLemma₄) (hU : U0) (k : FinitePadicSubfield l) (x : ℂ_[l]) (hx : ∀ σ, IsIsometryFixingField k σ → σ x = x) : x ∈ k.1 := by
  have hcl : IsClosed (k.1 : Set ℂ_[l]) := (hU l k).1
  obtain ⟨c, hc⟩ := hAx l
  haveI := k.2
  have halg : Algebra.IsAlgebraic ℚ_[l] k.1 := Algebra.IsAlgebraic.of_finite ℚ_[l] k.1
  have hx' : x ∈ closure (k.1 : Set ℂ_[l]) := by
    rw [Metric.mem_closure_iff]
    intro ε hε
    have hΔ : (0 : ℝ) < ε / (|c| + 1) := by positivity
    obtain ⟨y, hy, hxy⟩ := hc k.1 halg x (ε / (|c| + 1)) hΔ (fun σ hσ hfix => by
      rw [hx σ (And.intro hσ hfix), sub_self, norm_zero]; exact hΔ.le)
    refine ⟨y, hy, ?_⟩
    rw [dist_eq_norm]
    calc ‖x - y‖ ≤ c * (ε / (|c| + 1)) := hxy
      _ ≤ |c| * (ε / (|c| + 1)) := mul_le_mul_of_nonneg_right (le_abs_self c) hΔ.le
      _ < ε := by
        rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
        nlinarith [abs_nonneg c]
  rwa [hcl.closure_eq] at hx'

end PadicSections.G.GaloisFixedVectors
