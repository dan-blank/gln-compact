import ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.Reciprocity.Lattice
import ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.Reciprocity.AppellHumbert
import ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.ThetaFunctions.FiniteDimension
noncomputable section
open Matrix Filter Topology Complex
open scoped Real ComplexOrder
namespace ArtinSoluble.Z.K.Recip
variable {J : Type} [Fintype J] {L : Submodule ℤ (J → ℂ)} {H : Matrix J J ℂ} {θ : (J → ℂ) → ℂ} {z v : J → ℂ} {s : ℂ ≃+* ℂ}

theorem const_line (hL : IsLat L) (hH : H.IsHermitian) (hθ : θ ∈ theta L H) (hv : (herm H v v).re ≤ 0) (t : ℂ) : θ (t • v) = θ 0 := by
  have := (Th.diff hθ).continuous
  obtain ⟨x, hx⟩ := Th.exists_max hL (g := fun z => ‖normalisedValue H θ z‖) (by unfold normalisedValue; fun_prop) fun z a ha => by
    rw [← Th.norm_normalisedValue_shift hH, hθ.2 a ha]
  rw [← zero_smul ℂ v]
  refine (ent hθ.1 v).apply_eq_apply_of_bounded (isBounded_iff_forall_norm_le.2 ⟨‖normalisedValue H θ x‖, Set.forall_mem_range.2 fun t => ?_⟩) t 0
  rw [Th.eq_exp_mul_normalizedValue H θ, norm_mul]
  refine (mul_le_of_le_one_left (norm_nonneg _) ?_).trans (hx _)
  rw [norm_exp, Real.exp_le_one_iff, herm_smul_left, herm_smul_right, ← mul_assoc t, star_def, mul_conj, div_ofNat_re,
    re_ofReal_mul, re_ofReal_mul]
  nlinarith [mul_nonneg Real.pi_pos.le (normSq_nonneg t)]

theorem exists_form (s) (h : IsPol L H) : ∃ (m : ℕ) (H' : _) (q : (J → ℂ) → ℂ), m ≠ 0 ∧ IsVeryAmpleNormallyGenerated L (m • H) ∧ IsPol (lat L s) H' ∧
    (∀ (c : ℂ) v, q (c • v) = c ^ 2 * q v) ∧ ∀ θ ∈ theta L (m • H), (fun v => exp (q v) * cjs s θ v) ∈ theta (lat L s) H' := by
  obtain ⟨m, hm, a⟩ := exists_isVeryAmpleNormallyGenerated_nsmul h
  have a2 := a.nsmul two_ne_zero
  choose z hz using fun v => exists_rel s h (vs s v)
  choose c c0 hc using fun v => hz v _ a.pol
  have : ∀ (l : lat L s) v, ∃ e, IsConjugateThetaMultiple s L (m • H) (z v) (vs s (v + l)) (s.symm e * c v) := fun l v => by
    obtain ⟨d, -, hd⟩ := (hz v).add (mem_lat.1 l.2) _ a.pol
    exact ⟨s (d / c v), by simpa [c0] using hd⟩
  choose e he using this
  have k : ∀ θ ∈ theta L (m • H), ∀ (l : lat L s) v, cjs s θ (v + l) = e l v * cjs s θ v := fun θ hθ l v => by
    rw [cjs, cjs, he l v θ hθ, hc v θ hθ]; simp [mul_assoc]
  choose f hf f1 using fun v => exists_one a.pol (z v)
  have f0 : ∀ v, cjs s (f v) v ≠ 0 := fun v => by simp [cjs, hc v _ (hf v), f1, c0]
  obtain ⟨H', q, hH, ev, qa, q2, key⟩ := appell (isLat s h) e
    (fun l => by
      have A := (a.nice s (hf 0)).conj
      exact (((A _).comp (f := (· + l.1)) (by fun_prop)).div (A 0) (f0 0)).differentiableAt.congr_of_eventuallyEq
        (((A 0).continuousAt.eventually_ne (f0 0)).mono fun v hv => by simp [k _ (hf 0), hv]))
    (mul_right_cancel₀ (f0 0) (by rw [← k _ (hf 0)]; simp))
    (fun l v w => mul_right_cancel₀ (mul_ne_zero (f0 (v + w)) (f0 (v - w))) (by
      rw [mul_mul_mul_comm, ← k _ (hf _), ← k _ (hf _), add_right_comm, sub_add_eq_add_sub]
      simp only [cjs, ← map_mul, map_add (vs s) _ w, map_sub]
      rw [para a.pol ((he l v).pow a 2) ((hc w).pow a 2) (hf _) (hf _), para a.pol ((hc v).pow a 2) ((hc w).pow a 2) (hf _) (hf _)]
      simp; ring))
    (fun l n v => mul_right_cancel₀ (f0 v) (by simp only [mul_assoc, ← k _ (hf v), Submodule.coe_add]; congr 1; abel))
    fun l => mul_right_cancel₀ (f0 0) (by
      have n : ∀ v, cjs s (fun z => f 0 (-z)) v = cjs s (f 0) (-v) := by simp [cjs, cj, coef]
      rw [← k _ (hf 0)]; simpa [n] using k _ (neg_mem_theta (hf 0)) l 0)
  have mem : ∀ θ ∈ theta L (2 • m • H), (fun v => exp (q v) * cjs s θ v) ∈ theta (lat L s) H' := fun θ hθ =>
    Variety.mem_theta_iff.2 ⟨fun v => (qa v).cexp.mul ((a2.nice s hθ).conj v), fun l hl v => by
      rw [← mul_assoc, ← key ⟨l, hl⟩, cjs, cjs, (he ⟨l, hl⟩ v).pow a 2 θ hθ, (hc v).pow a 2 θ hθ]; simp; ring⟩
  refine ⟨2 * m, H', q, by omega, ?_⟩
  rw [← smul_smul]
  refine ⟨a2, ⟨isLat s h, .of_dotProduct_mulVec_pos hH fun v hv => ?_, ev⟩, q2, mem⟩
  refine pos_iff.2 ⟨lt_of_not_ge fun n => hv (funext fun j => ?_), (hH.im_star_dotProduct_mulVec_self v).symm⟩
  obtain ⟨θ, hθ, t0, t1⟩ := a2.tangent j
  have : ∀ t : ℂ, cjs s θ (t • star v) = 0 := by
    simpa [conjugateFunction_apply_zero, t0] using const_line (v := star v) (isLat s h) hH (mem θ hθ) (by rwa [herm, star_star])
  have : coef (cjs s θ) (star v) 1 = 0 := by simp [coef, this]
  simpa [(a2.nice s hθ).coeff_conjugateFunction, coef_eq hθ.1, t1] using this

theorem Rel.symm (r : Rel s L z (vs s v)) (h : IsPol L H) : Rel s.symm (lat L s) v (vs s.symm z) := by
  obtain ⟨m, H', q, -, a, h', -, mem⟩ := exists_form s h
  obtain ⟨w, hw⟩ := exists_rel s.symm h' (vs s.symm z)
  obtain ⟨y, hy⟩ := exists_rel s h (vs s w)
  suffices y - z ∈ L by
    simpa using hw.sub (rel_of_mem (z := w - v) (mem_lat.2 (by simpa using (hy.sub r).sub (rel_of_mem this))))
  by_contra n
  obtain ⟨θ, hθ, e, e'⟩ := a.separate n
  obtain ⟨η, hη, e1⟩ := exists_one a.pol z
  obtain ⟨c, c0, hc⟩ := hw _ h'
  obtain ⟨d, d0, hd⟩ := hy _ a.pol
  have : cj s.symm ((fun v => exp (q v) * cjs s θ v) * cjs s η) (vs s.symm z) =
      cj s.symm ((fun v => exp (q v) * cjs s η v) * cjs s θ) (vs s.symm z) := by
    congr 1; exact funext fun _ => mul_right_comm _ _ _
  rw [conjugateSeries_mul (mem_ok_of_mem_theta h' (mem _ hθ)) (a.nice s hη).cjs_mem_ok_symm, conjugateSeries_mul (mem_ok_of_mem_theta h' (mem _ hη)) (a.nice s hθ).cjs_mem_ok_symm,
    (a.nice s hη).conjugateSeries_symm_conjugateFunction, (a.nice s hθ).conjugateSeries_symm_conjugateFunction, hc _ (mem _ hθ)] at this
  simp [e, e', e1, c0, d0, cjs, hd _ hθ] at this

end ArtinSoluble.Z.K.Recip
