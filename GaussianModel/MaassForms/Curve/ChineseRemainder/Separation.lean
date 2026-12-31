import GaussianModel.MaassForms.Curve.ChineseRemainder.Interpolation

noncomputable section

namespace Maass.Curve.Remainder

open GaussianFoundations GaussianFoundations.Galois Lin.Sub Filter Topology Divisor Finset

variable {Ω Ω' : Lin} [Tensor Ω] [Complete Ω] [IsRich Ω] [Tensor Ω'] {G : HaarGroup} {P : Type} [MulAction G P] [Points G P] {ι : Type} [Finite ι]
  {C : Curve Ω G P} {v : C.Var} {T : Frame Ω G P} {σ : PartialFieldEmb v.const Ω'} {y y' : PPoint v.field Ω'} {ψ : Profile G} {A B : Ω.Sub ι} {ε : ℝ}

theorem dist_of_away (m : T ∈ v.frames) (e : y.Extends σ) (e' : y'.Extends σ) (l : 2 * ψ.mass ≤ T.width) (h : Away ψ y ψ y') :
    dist (y (T.K (ψ.about v.pt))) (y' (T.K (ψ.about v.pt))) = 2 * T.unit * ψ.mass := by
  have := rk_meet (y := (cond · y y')) (ψ := fun _ => ψ) m (Bool.forall_bool.2 ⟨e', e⟩) (by simp [Pairwise, h, h.symm])
  simp [meet, ← inf_assoc, inf_eq_right.2 (point_le m e ψ), l] at this
  rw [dist_eq_two_mul_excess, excess_eq_rank_sub_rank_inf₂, this, rk_point m, rk_point m, max_eq_left (by linarith [ψ.mass_nonneg])]; ring

theorem thin_point (b : v.field B) (p : 0 < ε) : ∀ᶠ α in thin G, ∀ T ∈ v.frames, On T.sitesᶜ B → ∀ {Ω' : Lin} [Tensor Ω'] (σ : PartialFieldEmb v.const Ω')
    (y : PPoint v.field Ω'), y.Extends σ → exc (σ (v.Γ T B)) ((y (T.K (α.about v.pt))).pow ι ⊔ y B) ≤ ε * α.mass * T.unit := by
  filter_upwards [thin_cell b p] with α h T m o Ω' _ σ y e
  have k := v.field_K m α
  grw [← h T m o v.pt, v.val_pt b, sup_comm, ← y.map_sup_pow b k (On.indep_compl (T.on_K _) o).symm, ← e.eq (v.const_Γ T B), sup_comm]
  exact y.exc_value_le₂ (v.const_le (v.const_Γ T B)) (Class.sup _ (Class.pow _ k) b)

theorem card_special (a : v.field A) (b : v.field B) (p : 0 < ε) : ∀ᶠ α in thin G, ∃ N, ∀ {Ω' : Lin} [Tensor Ω'] (σ : PartialFieldEmb v.const Ω')
    (y : Fin N → PPoint v.field Ω'), (∀ k, (y k).Extends σ) → (Pairwise fun a b => Away α (y a) α (y b)) → ∃ k, exc A B - ε < exc (y k A) (y k B) := by
  have q : 0 < ε / 8 := by positivity
  obtain ⟨A', a', dA⟩ := v.exists_subbundle_dist_lt₃ a q
  obtain ⟨B', b', dB⟩ := v.exists_subbundle_dist_lt₃ b q
  have fA := v.mem_field_of_bdl a'
  have fB := v.mem_field_of_bdl b'
  filter_upwards [thin_point fA q, thin_point fB q, thin_mass_pos] with α hA hB pos
  obtain ⟨N, big⟩ := exists_nat_gt ((v.ht A' + v.ht B') / (α.mass * (ε / 8)))
  rw [div_lt_iff₀ (by positivity)] at big
  obtain ⟨R, c, oA, oB⟩ := Site.exists_large ((eventually_on A').and (eventually_on B'))
  obtain ⟨T, m, w, d⟩ := v.exists_frame (N * α.mass) c
  replace oA := On.compl oA d
  replace oB := On.compl oB d
  refine ⟨N, fun {Ω' _} σ y e h => ?_⟩
  by_contra! n
  have z : meet σ y (fun _ => α) univ T = ⊥ := by simpa [w] using rk_meet m e h
  have H := rk_inf_pow_le (S := σ (v.Γ T A') ⊔ σ (v.Γ T B')) (r := rk (A' ⊔ B') - ε / 2) (ε := ε / 4 * α.mass * T.unit) (fun k => on_point m (y k) α)
    (fun k => ⟨y k A' ⊔ y k B', Class.sup _ ((y k).on fA oA) ((y k).on fB oB), by
      have := n k
      rw [exc, exc, (y k).rk_eq b] at this
      linarith [abs_le.1 ((abs_rk_sub_le ..).trans (dist_sup_sup A B A' B')) |>.2, (y k).dist_le a fA, (y k).dist_le b fB,
        abs_le.1 ((abs_rk_sub_le ..).trans (dist_sup_sup (y k A) (y k B) (y k A') (y k B'))) |>.1], by
      grw [sup_sup_distrib_left, excess_sup_sup, hA T m oA σ _ (e k), hB T m oB σ _ (e k)]; linarith⟩) univ (on_K σ m v.div_zero) z
  have S := Class.sup _ (v.const_Γ T A') (v.const_Γ T B')
  have k := v.const_K_zero m
  have w0 : 0 ≤ T.width := by rw [w]; positivity
  rw [← σ.map_sup (v.const_Γ ..) (v.const_Γ ..), ← σ.map_pow k, inf_eq_left.2 (σ.mono S (Class.pow _ k) (sup_le (v.Γ_le ..) (v.Γ_le ..))), σ.rk_eq S, σ.rk_eq k,
    T.rk_K_of_le (by simpa), mass_zero, card_univ, Fintype.card_fin] at H
  have s := rk_sup_add_inf (v.Γ T A') (v.Γ T B')
  have tA := v.dom_iff.2 ⟨fA, oA⟩
  have tB := v.dom_iff.2 ⟨fB, oB⟩
  rw [← v.Γ_inf m tA tB, v.rk_Γ m tA, v.rk_Γ m tB, v.rk_Γ m (Class.inf _ tA tB)] at s
  have i := v.h0_le_add (Class.inf _ fA fB) w0
  rw [v.h0_of_nonpos _ le_rfl] at i
  have : T.width * (rk (A' ⊔ B') - ε / 4) < v.h0 A' T.width + v.h0 B' T.width - v.h0 (A' ⊓ B') T.width := by
    linarith [v.le_ht a' T.width, v.le_ht b' T.width, congrArg (T.width * ·) (rk_sup_add_inf A' B'), congrArg (ε * ·) w, mul_nonneg w0 p.le]
  linarith [mul_lt_mul_of_pos_left this T.unit_pos, congrArg (ε * T.unit * ·) w]

end Maass.Curve.Remainder
