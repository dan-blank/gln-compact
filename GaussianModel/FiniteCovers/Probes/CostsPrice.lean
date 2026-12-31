import GaussianModel.FiniteCovers.Probes.Zeros.ProbeZeros

noncomputable section
namespace FiniteCoverTheory
open GaussianFoundations GaussianFoundations.Flag GaussianFoundations.Rules GaussianFoundations.Motives MeasureTheory Set Filter Real Probes
open Integers (placesOver PrimePlace)

variable {L : Lin} [World L] [Sheaves L] [Places L] {Z : Flow} (P : Plane L Z)

namespace Plane

theorem comass_mul_le_height_of_isProbe : ∃ C ≥ (1 : ℝ), ∀ ⦃w : ℕ⦄ ⦃β : Z → ℝ⦄ ⦃ξ η : ℝ⦄, 0 < w → P.IsTestProfile β ξ η → ∀ ⦃Y⦄, Bdl Y → P.K w β ≤ Y →
    comass β * (1 - sh (P.K w β) Y - C * η) ≤ ht Y := by
  obtain ⟨p, g⟩ := Probes.Zeros.exists_good P
  have lp := Probes.Zeros.log_pos p
  refine ⟨3 + log p, by linarith, fun w β ξ η n b Y y l => ?_⟩
  have w1 := (Nat.one_le_cast (α := ℝ)).2 n
  have m := b.mass_lt n
  have μ := b.pos
  have e := b.η_pos
  have x := P.neutral_of_const (P.const_mult w p (w - mass β))
  have top : P.mult w p (w - mass β) ⊔ Y = ⊤ := by
    refine top_unique ((eq_of_le_of_rk_le le_top ?_).ge.trans (sup_le_sup_left l _))
    have i := P.rk_van_K n (P.regular_prime p (w - mass β)) b.profile.profile le_rfl
    rw [P.T_width n, inf_top_eq, integral_prime, max_eq_left (sub_nonneg.2 m.le), ← mult, max_eq_right (by linarith)] at i
    have := congr(w * $(rk_sup_add_inf (P.mult w p (w - mass β)) (P.K w β)))
    rw [(b.fibred n).rk_top]
    exact le_of_mul_le_mul_left (by linarith [P.rk_mult n p (s := w - mass β) ⟨by linarith, by linarith⟩, P.mul_rk_K n b.profile.profile m.le]) (Nat.cast_pos.2 n)
  have key : (w - mass β - η * log p) * exp ξ * cork Y ≤ ht Y := by
    obtain d | d := le_or_gt (w - mass β - η * log p) 0
    · exact (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg d (exp_pos ξ).le) (jetCorank_nonneg Y)).trans (ht_nonneg y)
    have c := ((cost_lengthBound_sup x.1 y).le (K := ht Y) (by linarith [x.2, ht_nonneg (Bdl.inf x.1 y), ht_nonneg (Bdl.sup x.1 y)])).integral_le P.D p (mul_pos d (exp_pos ξ))
    rw [← le_div_iff₀' (by positivity)]
    refine le_trans (le_of_eq ?_) ((integral_congr_ae (g := fun _ => cork Y) ?_).ge.trans c)
    · simp
    filter_upwards [P.ae_at g, ae_liesOver P.D p] with v t o
    rw [top, sup_eq_right.2 ((b.redAt_mult_le t o.regular n d).trans ((redAt ..).mono l)), Spec.rk_eq, cork]
  have c : cork Y = mass β / w * (1 - sh (P.K w β) Y) := by
    rw [← (b.fibred n).jetCorank_eq_mass_div₂, mul_sub, corank_mul_share, excess_eq_corank_sub, sup_eq_left.2 l]; ring
  have s0 := sh_nonneg (P.K w β) Y
  have s1 := sub_nonneg.2 (sh_le_one (P.K w β) Y)
  have : (1 - (1 + log p) * η) * (exp ξ * mass β * (1 - sh (P.K w β) Y)) ≤ ht Y := by
    refine le_trans ?_ (le_trans (b := (w - mass β - η * log p) * exp ξ * cork Y) (a := (w - mass β - η * log p) / w * (exp ξ * mass β * (1 - sh (P.K w β) Y)))
      (by rw [c]; ring_nf; rfl) key)
    gcongr
    rw [le_div_iff₀ (by linarith)]; nlinarith [b.mass_le, mul_pos lp e]
  have u : 0 ≤ exp ξ * mass β * η * sh (P.K w β) Y * (3 + log p) := by positivity
  linarith [mul_le_mul_of_nonneg_right b.comass_le s1, mul_le_mul_of_nonneg_right b.le_comass (show 0 ≤ (3 + log p) * η by positivity)]

theorem price_cellFlag_bound_restrict_probe : ∃ C ≥ (1 : ℝ), ∀ ⦃w : ℕ⦄ ⦃β β' : Z → ℝ⦄ ⦃ξ η b ε : ℝ⦄ ⦃τ : Z → L.SubspaceFlag⦄, 0 < w → P.IsTestProfile β ξ η → IsOpenProfile β' → β' ≤ β →
    0 < mass β' → P.energy β' ≤ .ofReal (η * comass β) → 0 < b → CellIn P.IsSubspaceOfW τ → P.TruncatedHeightBoundPrice w β b ε (cellFlag (P.K w) β τ) →
    P.TruncatedHeightBoundPrice w β' b (C * (ε + b * η) * (mass β / mass β')) (cellFlag (P.K w) β' τ) := by
  obtain ⟨C, c, H⟩ := P.comass_mul_le_height_of_isProbe
  refine ⟨2 * (C + 3), by linarith, fun w β β' ξ η b ε τ n pr o l μ' en pb t ⟨σ, d, sc, hs⟩ => ?_⟩
  have μ := pr.pos
  have e := pr.η_pos
  have ν := pr.comass_pos
  have ε0 := dist_nonneg.trans d
  have w0 := (Nat.cast_pos (α := ℝ)).2 n
  have le := mass_mono o.profile pr.profile.profile l
  have F := pr.fibred n
  have F' := P.fibred o (le.trans_lt (pr.mass_lt n))
  have kk := P.K_anti w o.profile pr.profile.profile l
  let f : Flag.Map (Jets (P.K w β)) (Jets (P.K w β')) := ⟨fun Y => jet _ Y.1, fun _ _ l => (jet _).mono l, Jets.ext (sup_eq_right.2 kk), by ext; simp, mass β / mass β',
    fun X Y l => by
      have := sh_le_add (P.K w β') Y.1 X.1
      rw [← excess_of_ge₂ l, Jets.excess_jets_eq_div_corank, F.jetCorank_eq_mass_div₂, rk_jet, rk_jet, sub_le_iff_le_add']
      exact this.trans (by rw [F'.jetCorank_eq_mass_div₂]; field_simp; rfl)⟩
  have lip (X Y) : dist (f X) (f Y) ≤ mass β / mass β' * dist X Y := by
    have : dist (f X).1 (f Y).1 ≤ dist X.1 Y.1 := (dist_sup_sup ..).trans (by simp)
    rw [Jets.dist_def, Jets.dist_def, F.jetCorank_eq_mass_div₂, F'.jetCorank_eq_mass_div₂]; field_simp; exact this
  have eq (s) : cellFlag (P.K w) β' τ s = f (cellFlag (P.K w) β τ s) := by
    have N := t.stepwise.comp (· s)
    have x (ψ : Z → ℝ) : ∀ X ∈ N.finite.toFinset, ∀ z ∈ cellOf (τ · s) X, ψ z ≠ 0 → τ z s = id X := fun _ _ _ m _ => eq_of_mem_cellOf m
    have k : P.K w β' = glue N.finite.toFinset (fun X => P.K w ((cellOf (τ · s) X).indicator β)) fun X => P.K w ((cellOf (τ · s) X).indicator β') := by
      refine (F'.splits (N.isPartition β')).inf_eq.symm.trans (Finset.inf_congr rfl fun X _ => (sup_eq_left.2 ?_).symm)
      exact P.K_anti w (o.onOpen (isOpen_cellOf ..)).profile (pr.profile.onOpen (isOpen_cellOf ..)).profile fun z => indicator_le_indicator (l z)
    refine Jets.ext (show _ = (cellFlag (P.K w) β τ s).1 ⊔ P.K w β' from ?_)
    rw [F'.val_cellFlag t, F.val_cellFlag t, F.cellwise_eq_glue N (t.isIn · s) (N.isPartition β) (x β),
      F'.cellwise_eq_glue N (t.isIn · s) (N.isPartition β') (x β'), k, (F.splits (N.isPartition β)).glue_sup]
    refine Finset.inf_congr rfl fun X _ => (sup_eq_left.2 (le_sup_of_le_right ?_)).symm
    exact P.K_anti w (o.onOpen (isOpen_cellOf ..)).profile (pr.profile.onOpen (isOpen_cellOf ..)).profile fun z => indicator_le_indicator (l z)
  refine ⟨σ.map f, ((integrates_dist _ _).le ((integrates_dist (cellFlag (P.K w) β τ) σ).mul (mass β / mass β')) fun s => eq s ▸ lip ..).trans ?_, sc.map f, fun s => ?_⟩
  · rw [mul_comm]; gcongr; nlinarith [mul_pos pb e]
  obtain ⟨y, h⟩ := hs s
  obtain ⟨k, hk⟩ := P.ht_K_le_of_energy (le.trans_lt (pr.mass_lt n)) n (mul_pos e ν).le en
  refine ⟨Bdl.sup y k, show ht ((σ s).1 ⊔ P.K w β') ≤ comass β' * (1 - rk (jet (P.K w β') (σ s).1) + _) from ?_⟩
  have u := H n pr (Bdl.inf y k) (le_inf (σ s).ge kk)
  rw [Jets.rk_def] at h; rw [rk_jet]
  have r : mass β * (sh (P.K w β) (σ s).1 - sh (P.K w β) ((σ s).1 ⊓ P.K w β')) = mass β' * sh (P.K w β') (σ s).1 := by
    rw [sh, sh, sh, F.jetCorank_eq_mass_div₂, F'.jetCorank_eq_mass_div₂, excess_of_ge₂ (σ s).ge, excess_of_ge₂ (le_inf (σ s).ge kk), excess_eq_rank_sub_rank_inf₂]; field_simp; ring
  obtain ⟨lo, hi⟩ := pr.comass_mem o.profile.integrable o.nonneg fun z e => ((l z).trans e.le).antisymm (o.nonneg z)
  have s0 := sh_nonneg (P.K w β') (σ s).1
  have a₁ := mul_le_mul_of_nonneg_right pr.le_comass (sub_nonneg.2 (sh_mono (K := P.K w β) (inf_le_left (a := (σ s).1) (b := P.K w β'))))
  rw [mul_assoc, r] at a₁
  have a₂ : η * (exp ξ * (mass β' * sh (P.K w β') (σ s).1)) ≤ η * comass β := by
    grw [sh_le_one, mul_one, le, pr.le_comass]
  have a₃ : comass β * (ε / b + (C + 3) * η) ≤ comass β' * (2 * (C + 3) * (ε + b * η) * (mass β / mass β') / b) := calc
    _ ≤ 2 * exp ξ * mass β * ((C + 3) * (ε / b) + (C + 3) * η) := by
      gcongr
      · grw [pr.comass_le, pr.η_le]; norm_num
      · exact le_mul_of_one_le_left (by positivity) (by linarith)
    _ = exp ξ * mass β' * (2 * (C + 3) * (ε + b * η) * (mass β / mass β') / b) := by field_simp
    _ ≤ _ := by gcongr
  linarith [ht_sup_add_inf y k, mul_le_mul_of_nonneg_right hi s0]

end Plane
end FiniteCoverTheory
