import Functoriality.SmallRank.ClassFieldTheory.LocallyAlgebraic.PadicLogarithm
import Functoriality.SmallRank.ClassFieldTheory.LocallyAlgebraic.CharacterPeriods
import Functoriality.SmallRank.PadicHodgeTheory.PotentialDiagonalisability.BreuilKisinCrystallineLattices
import ArtinConjecture.GaloisFields.PadicHodgeTheory.DeRhamFamilies.TateCohomology
import ArtinConjecture.SolubleLayers.PadicPeriods.Hodge

set_option autoImplicit false

open ArtinSoluble.P Filter Topology ClassFieldsTheory.LA WeilDeligneTheory.S
open PadicHodge hiding io ep
open scoped Nat

namespace ArtinGaloisProofs.expr
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem fact_small : Tendsto (fun n : ℕ => ‖((n ! : ℕ) : ℂ_[p])‖) atTop (𝓝 0) := by
  have hp := norm_p_lt (p := p)
  have h0 := tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg (p : ℂ_[p])) hp
  refine Metric.tendsto_atTop.2 fun ε hε => ?_
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hε hp
  refine ⟨p * N, fun n hn => ?_⟩
  have hd : p ^ N ∣ n ! := by
    refine dvd_trans ?_ (Nat.factorial_dvd_factorial hn)
    clear hn hN
    induction N with
    | zero => simp
    | succ N ih =>
      have hsum : p * (N + 1) = p * N + p := by ring
      rw [hsum, pow_succ]
      exact dvd_trans (mul_dvd_mul ih (Nat.dvd_factorial (Fact.out : p.Prime).pos le_rfl))
        (Nat.factorial_mul_factorial_dvd_factorial_add (p * N) p)
  obtain ⟨m, hm⟩ := hd
  rw [dist_zero_right, norm_norm, hm, Nat.cast_mul, Nat.cast_pow, norm_mul, norm_pow]
  exact (mul_le_of_le_one_right (by positivity) (IsUltrametricDist.norm_natCast_le_one ℂ_[p] m)).trans_lt hN

theorem tendsto_pow_factorial_sub_one_div_lg {u : ℂ_[p]} (h : Nr u) :
    Tendsto (fun n : ℕ => (u ^ (n !) - 1) / ((n ! : ℕ) : ℂ_[p])) atTop (𝓝 (lg u)) := by
  have e : ∀ n : ℕ, ‖(u ^ (n !) - 1) / ((n ! : ℕ) : ℂ_[p]) - lg u‖ ≤
      ‖lg u‖ ^ 2 / ‖(p : ℂ_[p])‖ * ‖((n ! : ℕ) : ℂ_[p])‖ := fun n => by
    have hk : ((n ! : ℕ) : ℂ_[p]) ≠ 0 := Nat.cast_ne_zero.2 n.factorial_ne_zero
    obtain ⟨h1, h2⟩ := padicLog_zpow₃ h ((n ! : ℕ) : ℤ)
    rw [zpow_natCast] at h1 h2
    rw [Int.cast_natCast] at h2
    have h3 := isAttractingFixedPoint_one_add_pow_sub_one.sub h1
    have h4 : lg (u ^ (n !)) = kg (fun z => (1 + z) ^ p - 1) (p : ℂ_[p]) (u ^ (n !) - 1) := rfl
    rw [← h4, norm_sub_rev] at h3
    rw [show (u ^ (n !) - 1) / ((n ! : ℕ) : ℂ_[p]) - lg u =
      (u ^ (n !) - 1 - lg (u ^ (n !))) / ((n ! : ℕ) : ℂ_[p]) by rw [h2]; field_simp, norm_div,
      div_le_iff₀ (norm_pos_iff.2 hk)]
    refine h3.trans (le_of_eq ?_)
    rw [← norm_padicLog₃ h1, h2, norm_mul]; ring
  exact tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun _ => norm_nonneg _) e
    (by simpa using fact_small.const_mul (‖lg u‖ ^ 2 / ‖(p : ℂ_[p])‖)))

theorem plog_eq_of_map_eq_lg {K : Type} [NormedField K] (ψ : K →+* ℂ_[p]) (hψ : ∀ x, ‖ψ x‖ = ‖x‖) {x l : K}
    (h : Nr (ψ x)) (e : ψ l = lg (ψ x)) : padicLogarithm x = l := by
  refine Tendsto.limUnder_eq ?_
  refine (AddMonoidHomClass.isometry_of_norm ψ hψ).isEmbedding.tendsto_nhds_iff.2 ?_
  rw [e]
  refine (tendsto_pow_factorial_sub_one_div_lg h).congr fun n => ?_
  simp [Function.comp]

theorem io_plog_eq_lg {x : Qp p} (h : Nr (io x)) : io (padicLogarithm x) = lg (io x) := by
  obtain ⟨l, hl⟩ := alg_of (c := lg (io x)) ((ev_fix x).mono fun g hg => by rw [sigmaC_lg_eq_lg_sigmaC h, galois_action_embedding_comm, hg])
  rw [plog_eq_of_map_eq_lg io norm_padicComplexEmbedding h hl, hl]

theorem io_algebraMap_plog_eq_lg {x : ℚ_[p]} (h : Nr (io (algebraMap ℚ_[p] (Qp p) x))) :
    io (algebraMap ℚ_[p] (Qp p) (padicLogarithm x)) = lg (io (algebraMap ℚ_[p] (Qp p) x)) := by
  let ψ : ℚ_[p] →+* ℂ_[p] := io.comp (algebraMap ℚ_[p] (Qp p))
  have hψ : ∀ y, ‖ψ y‖ = ‖y‖ := fun y => (norm_padicComplexEmbedding _).trans (PadicAlgCl.norm_extends p y)
  have iso := AddMonoidHomClass.isometry_of_norm ψ hψ
  obtain ⟨l, hl⟩ : lg (ψ x) ∈ Set.range ψ :=
    iso.isClosedEmbedding.isClosed_range.mem_of_tendsto (tendsto_pow_factorial_sub_one_div_lg h)
      (.of_forall fun n => ⟨(x ^ (n !) - 1) / ((n ! : ℕ) : ℚ_[p]), by simp⟩)
  rw [plog_eq_of_map_eq_lg ψ hψ h hl]; exact hl

theorem eventually_io_logEps_eq_lg : ∀ᶠ g : Γ p in 𝓝 1,
    io (algebraMap ℚ_[p] (Qp p) (logEps g)) = lg (io (ep g)) :=
  eventually_near_one_padicCyclotomicChar.mono fun g hg => io_algebraMap_plog_eq_lg hg

variable {H : Subgroup (Γ p)} {η : Γ p → (Qp p)ˣ} (hH : IsOpen (H : Set (Γ p))) (hη : IsChar H η)

omit hH in
include hη in
theorem char_one : η 1 = 1 := by
  have := hη.1 1 H.one_mem 1 H.one_mem
  rw [one_mul] at this
  exact mul_right_eq_self₀.mp (Units.ext_iff.1 this).symm |>.elim (fun h => Units.ext (h.trans Units.val_one.symm)) (fun h => absurd h (η 1).ne_zero)

include hH hη in
theorem nr_char : ∀ᶠ g : Γ p in 𝓝 1, Nr (io (η g : Qp p)) := by
  have := (hη.2 1 H.one_mem).tendsto
  rw [nhdsWithin_eq_nhds.2 (hH.mem_nhds H.one_mem), char_one hη, Units.val_one] at this
  exact (tend_nr this p_pos).mono fun g hg => (norm_padicComplexEmbedding_sub_one _).trans_lt hg

theorem hasWt_unique {l : Γ p → Qp p} {s : Γ p} {a b : Qp p} (ha : HasWt l s a) (hb : HasWt l s b) :
    a = b := by
  obtain ⟨x, hx⟩ := ha
  obtain ⟨y, hy⟩ := hb
  have : Cob fun g => io (s⁻¹ (a - b)) * lg (io (ep g)) := by
    refine ⟨y - x, ((hx.and hy).and eventually_io_logEps_eq_lg).mono fun g ⟨⟨e1, e2⟩, e3⟩ => ?_⟩
    beta_reduce
    rw [map_sub (σC g), ← e3, ← map_mul]
    rw [show σC g y - σC g x - (y - x) = (σC g y - y) - (σC g x - x) by ring, ← e1, ← e2]
    change io _ = io _ - io _
    rw [← map_sub io]
    congr 1
    refine Eq.trans ?_ (map_sub (s⁻¹ : Γ p) _ _)
    rw [sub_sub_sub_cancel_left, ← smul_sub, Algebra.smul_def, map_mul, AlgEquiv.commutes, mul_comm]
  exact sub_eq_zero.1 ((map_eq_zero_iff (s⁻¹ : Γ p) (s⁻¹ : Γ p).injective).1 (not_cob this))

end
end ArtinGaloisProofs.expr
