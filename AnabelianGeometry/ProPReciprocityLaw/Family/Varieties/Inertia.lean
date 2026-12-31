import AnabelianGeometry.ProPReciprocityLaw.Family.Varieties.Basic
import AnabelianGeometry.ProPReciprocityLaw.Count.Defs

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.ProP.Family.Varieties
open Matrix ProP.Count

variable {g p : ℕ} [Fact p.Prime] {Ω Ω' : Mat g ℂ}

section
variable {ι : ℂ →+* ℂ_[p]} {κ : Type} [Fintype κ] {u v w : κ → ℂ}

theorem norm_comp_smul (c : ℂ) (u : κ → ℂ) : ‖ι ∘ (c • u)‖ = ‖ι c‖ * ‖ι ∘ u‖ := by
  rw [← norm_smul]
  exact congrArg _ (funext fun _ => map_mul ι _ _)

theorem norm_comp_pos (h : u ≠ 0) : 0 < ‖ι ∘ u‖ :=
  norm_pos_iff.2 fun h0 => h (funext fun i => by simpa using congrFun h0 i)

theorem norm_eq_of_norm_sub_lt {E : Type} [SeminormedAddCommGroup E] [IsUltrametricDist E] {x y : E}
    (h : ‖x - y‖ < ‖x‖) : ‖y‖ = ‖x‖ := by
  rw [norm_sub_rev] at h
  simpa [h.le] using IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm h.ne

theorem sameReduction_iff : SameReduction ι u v ↔
    ∃ c : ℂ, c ≠ 0 ∧ ‖ι ∘ (c • v)‖ = ‖ι ∘ u‖ ∧ ‖ι ∘ (u - c • v)‖ < ‖ι ∘ u‖ := by
  refine exists_congr fun c => ⟨fun h => ⟨fun h0 => by simp [h0] at h, ?_, h⟩, fun h => h.2.2⟩
  exact norm_eq_of_norm_sub_lt (by rwa [← map_comp_sub])

theorem sameReduction_smul (h : SameReduction ι u v) {c d : ℂ} (hc : c ≠ 0) (hd : d ≠ 0) :
    SameReduction ι (c • u) (d • v) := by
  obtain ⟨e, he⟩ := h
  refine ⟨c * e / d, ?_⟩
  rw [smul_smul, div_mul_cancel₀ _ hd, mul_smul, ← smul_sub, norm_comp_smul, norm_comp_smul]
  exact mul_lt_mul_of_pos_left he (by simpa)

theorem exists_norm_apply_eq (h : 0 < ‖ι ∘ u‖) : ∃ i, ‖ι (u i)‖ = ‖ι ∘ u‖ := by
  by_contra! H
  exact lt_irrefl _ ((pi_norm_lt_iff h).2 fun i => (norm_le_pi_norm (ι ∘ u) i).lt_of_ne (H i))

theorem sameReduction_symm (h : SameReduction ι u v) : SameReduction ι v u := by
  obtain ⟨c, h0, e, h⟩ := sameReduction_iff.1 h
  have : SameReduction ι (c • v) u :=
    ⟨1, by rwa [one_smul, e, map_comp_sub, norm_sub_rev, ← map_comp_sub]⟩
  simpa [h0] using sameReduction_smul this (inv_ne_zero h0) one_ne_zero

theorem sameReduction_trans (h : SameReduction ι u v) (k : SameReduction ι v w) :
    SameReduction ι u w := by
  obtain ⟨c, h0, e, h⟩ := sameReduction_iff.1 h
  obtain ⟨d, k⟩ := sameReduction_smul k h0 one_ne_zero
  rw [one_smul, e] at k
  refine ⟨d, ?_⟩
  rw [← sub_add_sub_cancel _ (c • v), map_comp_add]
  exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt h k)

theorem sameReduction_smul_iff {c d : ℂ} (hc : c ≠ 0) (hd : d ≠ 0) :
    SameReduction ι (c • u) (d • v) ↔ SameReduction ι u v :=
  ⟨fun h => by simpa [hc, hd] using sameReduction_smul h (inv_ne_zero hc) (inv_ne_zero hd),
    fun h => sameReduction_smul h hc hd⟩

end

variable {ι : ℂ ≃+* ℂ_[p]} {τ : ℂ ≃+* ℂ}

theorem isInertial_one : IsInertial ι 1 := ⟨fun _ => rfl, fun z _ => by simp⟩

theorem isInertial_mul {τ' : ℂ ≃+* ℂ} (h' : IsInertial ι τ') (h : IsInertial ι τ) :
    IsInertial ι (τ' * τ) := by
  refine ⟨fun z => (h'.1 _).trans (h.1 z), fun z hz => ?_⟩
  rw [← sub_add_sub_cancel _ (ι (τ z))]
  exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt
    (max_lt (h'.2 _ ((h.1 z).trans_le hz)) (h.2 z hz))

theorem isInertial_pow (h : IsInertial ι τ) (i : ℕ) : IsInertial ι (τ ^ i) := by
  induction i with
  | zero => exact isInertial_one
  | succ i ih => exact pow_succ τ i ▸ isInertial_mul ih h

theorem isInertial_inv (h : IsInertial ι τ) : IsInertial ι τ⁻¹ := by
  have e (z) : τ (τ⁻¹ z) = z := τ.apply_symm_apply z
  have loc : IsLocal ι τ⁻¹ := fun z => by rw [← h.1, e]
  refine ⟨loc, fun z hz => ?_⟩
  rw [norm_sub_rev]
  simpa only [e] using h.2 _ ((loc z).trans_le hz)

theorem inertial_apply_of_pow_eq_one (h : IsInertial ι τ) {N : ℕ} (hN : ¬p ∣ N) {ζ : ℂ}
    (hζ : ζ ^ N = 1) : τ ζ = ζ := by
  have N0 : N ≠ 0 := fun e => hN (e ▸ dvd_zero p)
  have n1 : ‖ι ζ‖ = 1 := (pow_eq_one_iff_of_nonneg (norm_nonneg _) N0).1
    (by rw [← norm_pow, ← map_pow, hζ]; simp)
  have ζ0 : ζ ≠ 0 := fun e => by simp [e] at n1
  by_contra H
  have sum : ∑ i ∈ Finset.range N, (τ ζ / ζ) ^ i = 0 := by
    rw [geom_sum_eq (mt eq_of_div_eq_one H), div_pow, ← map_pow, hζ]
    simp
  obtain ⟨i, -, hi⟩ := IsUltrametricDist.exists_norm_finset_sum_le_of_nonempty
    (Finset.nonempty_range_iff.2 N0) fun i => ι ((τ ζ / ζ) ^ i - 1)
  have nN : ‖(N : ℂ_[p])‖ = 1 := by
    rw [← map_natCast (algebraMap ℚ_[p] ℂ_[p]), norm_algebraMap']
    exact Padic.norm_natCast_eq_one_iff.2 ((Nat.Prime.coprime_iff_not_dvd Fact.out).2 hN)
  rw [← map_sum, Finset.sum_sub_distrib, sum, div_pow, div_sub_one (pow_ne_zero _ ζ0)] at hi
  exact (h.2 (ζ ^ i) (by simp [n1])).not_ge (by simpa [n1, nN] using hi)

theorem sameReduction_comp (h : IsInertial ι τ) {κ : Type} [Fintype κ] {u : κ → ℂ} (hu : u ≠ 0) :
    SameReduction (ι : ℂ →+* ℂ_[p]) u (τ ∘ u) := by
  have pos := norm_comp_pos (ι := (ι : ℂ →+* ℂ_[p])) hu
  obtain ⟨j, hj⟩ := exists_norm_apply_eq pos
  refine ⟨u j / τ (u j), (pi_norm_lt_iff pos).2 fun i => ?_⟩
  have le := norm_le_pi_norm ((ι : ℂ →+* ℂ_[p]) ∘ u) i
  rw [← hj] at pos le ⊢
  have h0 : u j ≠ 0 := by simpa using pos
  have : (u - (u j / τ (u j)) • τ ∘ u) i = u j * (u i / u j - τ (u i / u j)) := by
    simp only [Pi.sub_apply, Pi.smul_apply, Function.comp_apply, smul_eq_mul, map_div₀]
    field_simp
  rw [Function.comp_apply, this, map_mul, norm_mul, map_sub, norm_sub_rev]
  refine mul_lt_of_lt_one_right pos (h.2 _ ?_)
  rw [map_div₀, norm_div]
  exact (div_le_one pos).2 le

theorem sameReduction_of_proportional (h : IsInertial ι τ) {κ : Type} [Fintype κ] {u v : κ → ℂ}
    (hu : u ≠ 0) (k : ∃ c : ℂ, τ ∘ u = c • v) : SameReduction (ι : ℂ →+* ℂ_[p]) u v := by
  obtain ⟨⟨c, hc⟩, d, hd⟩ := And.intro k (sameReduction_comp h hu)
  exact ⟨d * c, by rwa [mul_smul, ← hc]⟩

theorem sameReduction_of_isInertial (h : IsInertial ι τ) (hΩ : IsPeriodMatrix Ω)
    (k : IsConjugate τ Ω Ω') : SameReduction (ι : ℂ →+* ℂ_[p]) (null Ω) (null Ω') :=
  sameReduction_of_proportional h (null_ne_zero hΩ) k.2

theorem isSpecialisationMatrix_of_isInertial {l : ℕ} [Fact l.Prime] (h : IsInertial ι τ)
    (hΩ : IsPeriodMatrix Ω) {γ} (k : IsTateMatrix (l := l) τ Ω Ω' γ) :
    IsSpecialisationMatrix (ι : ℂ →+* ℂ_[p]) Ω Ω' γ := fun a m m' e =>
  sameReduction_of_proportional h (coord_ne_zero hΩ _) (k a m m' e)

end MainClauses.AnabelianReciprocity.ProP.Family.Varieties
