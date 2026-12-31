import AbelianVarieties.PadicPeriodBound.HeightLimitLattices.Parts.Rows
import AbelianVarieties.PadicPeriodBound.HeightLimitLattices.Partitions.ShiftedSumNorm

open Filter Topology Matrix Fintype NumberField
open scoped NNReal Kronecker
noncomputable section
namespace HeightLimitLattices
open AbcFoundations HCone
universe u v

section Fin
variable {Ω Ω' Γ Γ' : Type} [Fintype Ω] [Fintype Ω'] [Fintype Γ] [Fintype Γ'] {ε ε' : ℝ}
def av (φ : Ω → ℝ) : ℝ := (∑ x, φ x) / card Ω
theorem IsNearUniform.ins {Ω Γ : Type} {i i' : Fintype Ω} {j j' : Fintype Γ} {f : Ω → Γ} (h : @IsNearUniform _ _ i j ε f) : @IsNearUniform _ _ i' j' ε f := by
  cases Subsingleton.elim i i'; cases Subsingleton.elim j j'; exact h
theorem Unif.ins {Ω Γ : Type} {i i' : Fintype Ω} {f : Ω → Γ} (h : @Unif _ _ i f) : @Unif _ _ i' f := by
  cases Subsingleton.elim i i'; exact h
open Classical in
theorem average_comp_sub_average (f : Ω → Γ) (φ : Γ → ℝ) : av (fun ω => φ (f ω)) - av φ =
    ∑ a, φ a * (((Finset.univ.filter fun ω => f ω = a).card : ℝ) / card Ω - 1 / card Γ) := by
  rw [av, av, ← Finset.sum_fiberwise Finset.univ f, Finset.sum_div, Finset.sum_div, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_congr rfl (g := fun _ => φ a) fun ω h => by rw [(Finset.mem_filter.1 h).2], Finset.sum_const, nsmul_eq_mul]
  ring
theorem nu_iff {f : Ω → Γ} : IsNearUniform ε f ↔ ∀ φ : Γ → ℝ, (∀ a, |φ a| ≤ 1) → av (fun ω => φ (f ω)) - av φ ≤ ε := by
  classical
  refine ⟨fun h φ hφ => ?_, fun h => ?_⟩
  · rw [average_comp_sub_average]
    refine le_trans (Finset.sum_le_sum fun a _ => (le_abs_self _).trans ?_) h
    rw [abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) (hφ a)
  · simp only [average_comp_sub_average] at h
    have := h (fun a => SignType.sign (((Finset.univ.filter fun ω => f ω = a).card : ℝ) / card Ω - 1 / card Γ)) fun a => by
      generalize SignType.sign (_ : ℝ) = s
      cases s <;> simp
    simpa only [sign_mul_self, IsNearUniform] using this
theorem average_le_of_forall_le {φ : Ω → ℝ} {c : ℝ} (h0 : 0 ≤ c) (h : ∀ x, φ x ≤ c) : av φ ≤ c := by
  refine div_le_of_le_mul₀ (Nat.cast_nonneg _) h0 ((Finset.sum_le_sum fun x _ => h x).trans ?_)
  simp [mul_comm]
theorem abs_average_le_one {φ : Ω → ℝ} (h : ∀ x, |φ x| ≤ 1) : |av φ| ≤ 1 := by
  refine abs_le.2 ⟨?_, average_le_of_forall_le zero_le_one fun x => (abs_le.1 (h x)).2⟩
  have := average_le_of_forall_le (φ := fun x => -φ x) zero_le_one fun x => by linarith [(abs_le.1 (h x)).1]
  rw [av, Finset.sum_neg_distrib, neg_div] at this
  rw [av]; linarith
theorem average_prod_eq_iterated (φ : Ω × Ω' → ℝ) : av φ = av fun b => av fun a => φ (a, b) := by
  simp only [av, Fintype.sum_prod_type_right, card_prod, ← Finset.sum_div]
  push_cast; rw [div_div]
theorem IsNearUniform.mono {f : Ω → Γ} (h : IsNearUniform ε f) (l : ε ≤ ε') : IsNearUniform ε' f := le_trans h l
theorem Unif.nu [Nonempty Ω] {f : Ω → Γ} (h : Unif f) (h0 : 0 ≤ ε) : IsNearUniform ε f := by
  classical
  refine le_trans (Finset.sum_eq_zero fun a _ => ?_).le h0
  have h1 : (card Ω : ℝ) = card Γ * (Finset.univ.filter fun ω => f ω = a).card := by
    have := h.card_eq a
    exact_mod_cast (by convert this)
  have h2 : (card Ω : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have h3 : (card Γ : ℝ) ≠ 0 := fun e => h2 (by rw [h1, e, zero_mul])
  rw [abs_eq_zero, sub_eq_zero, div_eq_div_iff h2 h3, one_mul, mul_comm]
  convert h1.symm
theorem IsNearUniform.comp {f : Ω → Γ} {g : Γ → Γ'} (h : IsNearUniform ε f) (h' : IsNearUniform ε' g) : IsNearUniform (ε + ε') fun ω => g (f ω) :=
  nu_iff.2 fun φ hφ => by linarith [nu_iff.1 h (fun a => φ (g a)) fun a => hφ _, nu_iff.1 h' φ hφ]
theorem IsNearUniform.comp_unif [Nonempty Ω] {f : Ω → Γ} {g : Γ → Γ'} (h : IsNearUniform ε f) (h' : Unif g) : IsNearUniform ε fun ω => g (f ω) :=
  haveI : Nonempty Γ := ⟨f (Classical.arbitrary _)⟩
  add_zero ε ▸ h.comp (h'.nu le_rfl)
theorem IsNearUniform.comp_bij [Nonempty Ω] {f : Ω → Γ} {g : Γ → Γ'} (h : IsNearUniform ε f) (h' : Function.Bijective g) :
    IsNearUniform ε fun ω => g (f ω) := h.comp_unif (unif_of_bijective h')
theorem IsNearUniform.precomp [Nonempty Ω'] {f : Ω → Γ} (h : IsNearUniform ε f) {e : Ω' → Ω} (he : Unif e) : IsNearUniform ε fun ω => f (e ω) :=
  zero_add ε ▸ (he.nu le_rfl).comp h
theorem IsNearUniform.prod {f : Ω × Ω' → Γ} {g : Ω' → Γ'} (h0 : 0 ≤ ε) (h : ∀ b, IsNearUniform ε fun a => f (a, b)) (h' : IsNearUniform ε' g) :
    IsNearUniform (ε + ε') fun w => (f w, g w.2) := nu_iff.2 fun φ hφ => by
  have h1 := nu_iff.1 h' (fun y => av fun x => φ (x, y)) fun y => abs_average_le_one fun x => hφ _
  have h2 := average_le_of_forall_le h0 fun b => nu_iff.1 (h b) (fun x => φ (x, g b)) fun x => hφ _
  rw [av, Finset.sum_sub_distrib, sub_div] at h2
  rw [average_prod_eq_iterated, average_prod_eq_iterated φ]
  change av (fun b => av fun a => φ (f (a, b), g b)) - av (fun b => av fun x => φ (x, g b)) ≤ ε at h2
  linarith
theorem IsNearUniform.unif {f : Ω → Γ} (h : IsNearUniform 0 f) : Unif f := by
  classical
  intro a b
  rcases isEmpty_or_nonempty Ω with _ | _
  · simp [Finset.univ_eq_empty]
  have k := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => abs_nonneg _).1
    (le_antisymm h (Finset.sum_nonneg fun _ _ => abs_nonneg _))
  have h2 : (card Ω : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have := (sub_eq_zero.1 (abs_eq_zero.1 (k a (Finset.mem_univ _)))).trans
    (sub_eq_zero.1 (abs_eq_zero.1 (k b (Finset.mem_univ _)))).symm
  exact_mod_cast (div_left_inj' h2).1 this
theorem Unif.prod [Nonempty Ω] [Nonempty Ω'] {f : Ω × Ω' → Γ} {g : Ω' → Γ'} (h : ∀ b, Unif fun a => f (a, b))
    (h' : Unif g) : Unif fun w => (f w, g w.2) :=
  IsNearUniform.unif (add_zero (0 : ℝ) ▸ IsNearUniform.prod le_rfl (fun b => (h b).nu le_rfl) (h'.nu le_rfl))
theorem IsNearUniform.pi {ι : Type} [Fintype ι] [DecidableEq ι] {W Δ : ι → Type} [∀ i, Fintype (W i)] [∀ i, Fintype (Δ i)]
    [∀ i, Nonempty (W i)] {f : ∀ i, W i → Δ i} (h0 : 0 ≤ ε) (h : ∀ i, IsNearUniform ε (f i)) :
    IsNearUniform (card ι * ε) fun (w : ∀ i, W i) i => f i (w i) := by
  revert W Δ
  refine Fintype.induction_empty_option (P := fun ι _ => ∀ [DecidableEq ι] {W Δ : ι → Type} [∀ i, Fintype (W i)]
    [∀ i, Fintype (Δ i)] [∀ i, Nonempty (W i)] {f : ∀ i, W i → Δ i}, (∀ i, IsNearUniform ε (f i)) →
    IsNearUniform (card ι * ε) fun (w : ∀ i, W i) i => f i (w i)) ?_ ?_ ?_ ι
  · intro α β _ e ih _ W Δ _ _ _ f h
    classical
    letI := Fintype.ofEquiv β e.symm
    have := ((ih (f := fun a => f (e a)) fun a => h _).precomp
      (unif_equiv (Equiv.piCongrLeft W e).symm)).comp_bij (Equiv.piCongrLeft Δ e).bijective
    rw [card_congr e] at this
    convert this using 2 with w
    refine (Equiv.symm_apply_eq _).1 (funext fun a => ?_)
    simp [Equiv.piCongrLeft_symm_apply]
  · intro _ W Δ _ _ _ f _
    exact Unif.nu (fun a b => by rw [Subsingleton.elim a b]) (by simp)
  · intro α _ ih _ W Δ _ _ _ f h
    classical
    have := ((IsNearUniform.prod (f := fun w : W none × ∀ a, W (some a) => f none w.1) h0 (fun _ => h none)
      (ih (f := fun a => f (some a)) fun a => h _)).precomp
      (unif_equiv (Equiv.piOptionEquivProd (β := W)))).comp_bij (Equiv.piOptionEquivProd (β := Δ)).symm.bijective
    rw [card_option]
    convert this using 1
    · push_cast; ring
    · funext w i
      cases i <;> rfl
theorem Unif.pi {ι : Type} [Fintype ι] [DecidableEq ι] {W Δ : ι → Type} [∀ i, Fintype (W i)] [∀ i, Fintype (Δ i)]
    [∀ i, Nonempty (W i)] {f : ∀ i, W i → Δ i} (h : ∀ i, Unif (f i)) : Unif fun (w : ∀ i, W i) i => f i (w i) :=
  IsNearUniform.unif (mul_zero (card ι : ℝ) ▸ IsNearUniform.pi le_rfl fun i => (h i).nu le_rfl)
theorem det_top (f : Ω → Γ) : Det (card Γ) ⊤ (Setoid.ker f) :=
  det_ker_iff.2 fun _ => ⟨Finset.univ, le_rfl, fun _ _ => Finset.mem_univ _⟩
end Fin
end HeightLimitLattices
