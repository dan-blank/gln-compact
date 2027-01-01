import Mathlib
import ForMathlib.Compatibility.MemLp
import AnabelianGeometry.Foundations.Statements.CurveModels.Part08
import AnabelianGeometry.Foundations.GaloisRepresentations.TateModuleLift.LevelPoints
noncomputable section
open Classical Filter Matrix Topology
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
open ArtinSchreierPicard (Val IsPrincipalDivisorOf Ac OnK PicardTorsionBasis Fx)

theorem exists_padic_limit_norm_sub_le_pow {l : ℕ} [Fact l.Prime] (a : ℕ → ℚ_[l]) (h : ∀ n, ‖a (n + 1) - a n‖ ≤ ‖(l : ℚ_[l])‖ ^ n) :
    ∃ L, ∀ n, ‖L - a n‖ ≤ ‖(l : ℚ_[l])‖ ^ n := by
  have hl1 : ‖(l : ℚ_[l])‖ < 1 := (Padic.norm_p_lt_one (p := l))
  have hl0 : 0 ≤ ‖(l : ℚ_[l])‖ := norm_nonneg _
  have hb : ∀ n m, n ≤ m → ‖a m - a n‖ ≤ ‖(l : ℚ_[l])‖ ^ n := by
    intro n m hnm
    induction m, hnm using Nat.le_induction with
    | base => simp
    | succ m hnm ih =>
      have e : a (m + 1) - a n = (a (m + 1) - a m) + (a m - a n) := by ring
      rw [e]
      refine (Padic.nonarchimedean _ _).trans (max_le ?_ ih)
      exact (h m).trans (pow_le_pow_of_le_one hl0 hl1.le hnm)
  have hc : CauchySeq a := by
    rw [Metric.cauchySeq_iff']
    intro ε hε
    obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hε hl1
    exact ⟨N, fun n hn => by rw [dist_eq_norm]; exact (hb N n hn).trans_lt hN⟩
  obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete hc
  refine ⟨L, fun n => ?_⟩
  exact le_of_tendsto ((hL.sub_const (a n)).norm) (eventually_atTop.2 ⟨n, fun m hm => hb n m hm⟩)

end PadicSections.G.LocalCurveModels
