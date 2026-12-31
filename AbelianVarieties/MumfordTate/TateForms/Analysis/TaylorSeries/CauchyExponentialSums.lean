import AbelianVarieties.MumfordTate.TateForms.Analysis.TaylorSeries.Recursion

open Complex MvPowerSeries
open scoped ContDiff

namespace MumfordTateTateForms
variable {σ τ : Type} [Fintype σ] [DecidableEq σ] [Fintype τ] [DecidableEq τ] {F G : (σ → ℂ) → ℂ}

theorem analyticAt_partialDeriv_of_analyticAt {H : (σ → ℂ) → ℂ} {z : σ → ℂ} (hH : AnalyticAt ℂ H z) (k : σ) :
    AnalyticAt ℂ (partialDerivAt k H) z := by
  have h1 : AnalyticAt ℂ (fderiv ℂ H) z := hH.fderiv
  have h2 := (ContinuousLinearMap.apply ℂ ℂ (Pi.single k (1 : ℂ) : σ → ℂ)).analyticAt
    (fderiv ℂ H z) |>.comp h1
  exact h2

theorem analyticAt_foldr_partialDeriv_list {H : (σ → ℂ) → ℂ} {z : σ → ℂ} (L : List σ) (hH : AnalyticAt ℂ H z) :
    AnalyticAt ℂ (L.foldr partialDerivAt H) z := by
  induction L with
  | nil => exact hH
  | cons k L ih => exact analyticAt_partialDeriv_of_analyticAt ih k

theorem analyticAt_iterate_partialDeriv {H : (σ → ℂ) → ℂ} {z : σ → ℂ} (k : σ) (j : ℕ) (hH : AnalyticAt ℂ H z) :
    AnalyticAt ℂ ((partialDerivAt k)^[j] H) z := by
  induction j with
  | zero => exact hH
  | succ j ih => rw [Function.iterate_succ_apply']; exact analyticAt_partialDeriv_of_analyticAt ih k

theorem foldr_partialDeriv_replicate (H : (σ → ℂ) → ℂ) (k : σ) (j : ℕ) :
    (List.replicate j k).foldr partialDerivAt H = (partialDerivAt k)^[j] H := by
  induction j with
  | zero => rfl
  | succ j ih => rw [List.replicate_succ, List.foldr_cons, ih, Function.iterate_succ_apply']

theorem eqOn_partialDeriv_of_eqOn {U : Set (σ → ℂ)} (hU : IsOpen U) {H H' : (σ → ℂ) → ℂ} (h : Set.EqOn H H' U)
    (k : σ) : Set.EqOn (partialDerivAt k H) (partialDerivAt k H') U := by
  intro z hz
  simp only [partialDerivAt]
  rw [Filter.EventuallyEq.fderiv_eq (Filter.eventuallyEq_of_mem (hU.mem_nhds hz) h)]

theorem partialDeriv_comm_of_analyticAt {H : (σ → ℂ) → ℂ} {z : σ → ℂ} (hH : AnalyticAt ℂ H z) (a b : σ) :
    partialDerivAt a (partialDerivAt b H) z = partialDerivAt b (partialDerivAt a H) z := by
  have hd : DifferentiableAt ℂ (fderiv ℂ H) z := hH.fderiv.differentiableAt
  have e : ∀ u v : σ → ℂ, fderiv ℂ (fun w => fderiv ℂ H w v) z u = fderiv ℂ (fderiv ℂ H) z u v := by
    intro u v
    rw [fderiv_clm_apply hd (differentiableAt_const v)]
    simp
  have hs := (hH.contDiffAt (n := ω)).isSymmSndFDerivAt_of_omega
  show fderiv ℂ (fun w => fderiv ℂ H w (Pi.single b 1)) z (Pi.single a 1) =
    fderiv ℂ (fun w => fderiv ℂ H w (Pi.single a 1)) z (Pi.single b 1)
  rw [e, e]
  exact hs _ _

theorem eqOn_foldr_partialDeriv_of_perm {U : Set (σ → ℂ)} (hU : IsOpen U) {H : (σ → ℂ) → ℂ}
    (hH : ∀ z ∈ U, AnalyticAt ℂ H z) {L L' : List σ} (h : L.Perm L') :
    Set.EqOn (L.foldr partialDerivAt H) (L'.foldr partialDerivAt H) U := by
  induction h with
  | nil => exact fun _ _ => rfl
  | cons x _ ih => exact eqOn_partialDeriv_of_eqOn hU ih x
  | swap x y l =>
    intro z hz
    exact partialDeriv_comm_of_analyticAt (analyticAt_foldr_partialDeriv_list l (hH z hz)) y x
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

theorem iteratedDeriv_update_eq_iterate_partialDeriv {U : Set (σ → ℂ)} (hU : IsOpen U) {H : (σ → ℂ) → ℂ}
    (hH : ∀ z ∈ U, AnalyticAt ℂ H z) (z : σ → ℂ) (k : σ) (j : ℕ) : ∀ t : ℂ,
    Function.update z k t ∈ U →
    iteratedDeriv j (fun s => H (Function.update z k s)) t = (partialDerivAt k)^[j] H (Function.update z k t) := by
  induction j with
  | zero => intro t _; simp
  | succ j ih =>
    intro t ht
    have hV : IsOpen {s : ℂ | Function.update z k s ∈ U} :=
      hU.preimage (continuous_const.update k continuous_id)
    have hev : iteratedDeriv j (fun s => H (Function.update z k s)) =ᶠ[nhds t]
        fun s => (partialDerivAt k)^[j] H (Function.update z k s) :=
      Filter.eventuallyEq_of_mem (hV.mem_nhds ht) (fun s hs => ih s hs)
    rw [iteratedDeriv_succ, hev.deriv_eq, Function.iterate_succ_apply']
    have han : AnalyticAt ℂ ((partialDerivAt k)^[j] H) (Function.update z k t) := analyticAt_iterate_partialDeriv k j (hH _ ht)
    have hd := han.differentiableAt.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_update z k t)
    exact hd.deriv

theorem norm_update_le_of_norm_le {R : ℝ} (hR : 0 ≤ R) {z : σ → ℂ} (hz : ‖z‖ ≤ R) (k : σ) {t : ℂ}
    (ht : ‖t‖ ≤ R) : ‖Function.update z k t‖ ≤ R := by
  refine (pi_norm_le_iff_of_nonneg hR).mpr fun i => ?_
  by_cases hi : i = k
  · subst hi; simpa using ht
  · rw [Function.update_of_ne hi]; exact (norm_le_pi_norm z i).trans hz

theorem cauchy_estimate_foldr_partialDeriv {R M : ℝ} (hR : 0 < R) {U : Set (σ → ℂ)} (hU : IsOpen U)
    (hBU : Metric.closedBall (0 : σ → ℂ) R ⊆ U) (hF : ∀ z ∈ U, AnalyticAt ℂ F z)
    (hM : ∀ z, ‖z‖ ≤ R → ‖F z‖ ≤ M) (n : ℕ) :
    ∀ L : List σ, L.length = n → ∀ z : σ → ℂ, ‖z‖ ≤ R → (∀ k ∈ L, z k = 0) →
      ‖L.foldr partialDerivAt F z‖ ≤ (∏ s, ((L.count s).factorial : ℝ)) * M / R ^ n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro L hL z hz h0
  have hzU : z ∈ U := hBU (by simpa using hz)
  cases L with
  | nil =>
    subst hL
    simpa using hM z hz
  | cons k L0 =>
    have hkL : k ∈ k :: L0 := List.mem_cons_self
    have hzk : z k = 0 := h0 k hkL
    set L := k :: L0 with hLdef
    set j := L.count k with hj
    set L' := L.filter (fun s => s ≠ k) with hL'
    have hmem' : ∀ s ∈ L', s ∈ L ∧ s ≠ k := by
      intro s hs; simpa [L'] using hs
    have hck : L'.count k = 0 := List.count_eq_zero.mpr fun h => (hmem' k h).2 rfl
    have hcs : ∀ s, s ≠ k → L'.count s = L.count s := by
      intro s hs
      simp only [L']
      rw [List.count_filter]
      simpa using hs
    have hperm : L.Perm (List.replicate j k ++ L') := by
      rw [List.perm_iff_count]
      intro a
      rw [List.count_append, List.count_replicate]
      by_cases ha : a = k
      · subst ha; simp [hck, j]
      · simp [hcs a ha, Ne.symm ha]
    have hj1 : 1 ≤ j := List.count_pos_iff.mpr hkL
    have hlen : n = j + L'.length := by rw [← hL, hperm.length_eq]; simp
    have hlt : L'.length < n := by omega
    have hprod : (∏ s, ((L.count s).factorial : ℝ)) = (j.factorial : ℝ) *
        ∏ s, ((L'.count s).factorial : ℝ) := by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k)]
      rw [← Finset.mul_prod_erase Finset.univ (fun s => ((L'.count s).factorial : ℝ))
        (Finset.mem_univ k), hck]
      simp only [Nat.factorial_zero, Nat.cast_one, one_mul]
      congr 1
      exact Finset.prod_congr rfl fun s hs => by
        rw [hcs s (Finset.ne_of_mem_erase hs)]
    set G := L'.foldr partialDerivAt F with hG
    have hGan : ∀ w ∈ U, AnalyticAt ℂ G w := fun w hw => analyticAt_foldr_partialDeriv_list L' (hF w hw)
    have hEq : L.foldr partialDerivAt F z = (partialDerivAt k)^[j] G z := by
      rw [eqOn_foldr_partialDeriv_of_perm hU hF hperm hzU, List.foldr_append, foldr_partialDeriv_replicate]
    have hupd0 : Function.update z k 0 = z := by
      rw [← hzk]; exact Function.update_eq_self k z
    have hit := iteratedDeriv_update_eq_iterate_partialDeriv hU hGan z k j 0 (by rw [hupd0]; exact hzU)
    rw [hupd0] at hit
    set C := (∏ s, ((L'.count s).factorial : ℝ)) * M / R ^ L'.length with hC
    have hdiff : DiffContOnCl ℂ (fun s => G (Function.update z k s)) (Metric.ball 0 R) := by
      apply DifferentiableOn.diffContOnCl
      rw [closure_ball (0 : ℂ) hR.ne']
      intro t ht
      have ht' : ‖t‖ ≤ R := by simpa using ht
      have hu : Function.update z k t ∈ U := hBU (by simpa using norm_update_le_of_norm_le hR.le hz k ht')
      exact ((hGan _ hu).differentiableAt.comp t
        (hasDerivAt_update z k t).differentiableAt).differentiableWithinAt
    have hbd : ∀ t ∈ Metric.sphere (0 : ℂ) R, ‖G (Function.update z k t)‖ ≤ C := by
      intro t ht
      have ht' : ‖t‖ ≤ R := by simp at ht; rw [ht]
      refine ih _ hlt L' rfl _ (norm_update_le_of_norm_le hR.le hz k ht') fun s hs => ?_
      obtain ⟨hsL, hsk⟩ := hmem' s hs
      rw [Function.update_of_ne hsk]
      exact h0 s hsL
    have hc := norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le j hR hdiff hbd
    rw [hit] at hc
    rw [hEq, hprod, hlen]
    calc ‖(partialDerivAt k)^[j] G z‖ ≤ j.factorial * C / R ^ j := hc
      _ = _ := by rw [hC, pow_add]; field_simp

theorem norm_taylorCoeff_le₃ {R M : ℝ} (hR : 0 < R) (hF : AnalyticOnNhd ℂ F (Metric.closedBall 0 R))
    (hM : ∀ z, ‖z‖ ≤ R → ‖F z‖ ≤ M) (d : σ →₀ ℕ) : ‖coeff d (tc F)‖ ≤ M / R ^ d.degree := by
  have hU : IsOpen {x | AnalyticAt ℂ F x} := isOpen_analyticAt (𝕜 := ℂ) (f := F)
  have hcoef : coeff d (tc F) =
      (d.toMultiset.toList.foldr partialDerivAt F) 0 / ∏ k, ((d k).factorial : ℂ) := rfl
  have hcount : ∀ s, d.toMultiset.toList.count s = d s := by
    intro s
    rw [← Multiset.coe_count, Multiset.coe_toList, Finsupp.count_toMultiset]
  have hlen : d.toMultiset.toList.length = d.degree := by
    rw [Multiset.length_toList, Finsupp.card_toMultiset, Finsupp.degree_apply]; rfl
  have key := cauchy_estimate_foldr_partialDeriv hR hU (fun x hx => hF x hx) (fun z hz => hz) hM _ _ hlen 0
    (by simp [hR.le]) (fun _ _ => rfl)
  simp only [hcount] at key
  have hP : (0 : ℝ) < ∏ k, ((d k).factorial : ℝ) :=
    Finset.prod_pos fun k _ => by exact_mod_cast (d k).factorial_pos
  rw [hcoef, norm_div, norm_prod]
  simp only [Complex.norm_natCast]
  rw [div_le_iff₀ hP]
  calc _ ≤ _ := key
    _ = _ := by ring

end MumfordTateTateForms
