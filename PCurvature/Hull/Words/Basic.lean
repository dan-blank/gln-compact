import PCurvature.Hull.Discs.Legs
import PCurvature.Hull.Discs.Sizes

namespace PCurvatureTheory.Hull
open Filter NumberField Real

variable {F : Type} [Field F] [NumberField F] {m σ κ κ' κ'' γ γ' α α' : Type} [Fintype σ] [DecidableEq σ]

namespace Env
variable (e : Env F γ α) (M : ℕ)

theorem mat_sub (V W : Matrix κ' κ (Word F σ γ α)) : e.mat M (V - W) = e.mat M V - e.mat M W := by ext; simp [mat]

end Env

section
variable (c : γ → γ') (a : α → α')

def Letter.rename : Letter F σ γ α → Letter F σ γ' α'
  | rem s b n => rem s b (c n)
  | band s k k' => band s (c k) (c k')
  | const x => const (a x)

noncomputable def Word.rename : Word F σ γ α →+* Word F σ γ' α' := FreeRing.map (Letter.rename c a)

noncomputable def Recipe.rename (R : Recipe F m σ γ α) : Recipe F m σ γ' α' :=
  { I := R.I, J := R.J, test := R.test.map (Word.rename c a), out := R.out.map (Word.rename c a) }

@[simps] def Env.comap (e : Env F γ' α') : Env F γ α := ⟨e.conj, e.cut ∘ c, e.const ∘ a⟩

variable (e : Env F γ' α') (M : ℕ)

theorem Word.eval_of (l : Letter F σ γ' α') : Word.eval e M (.of l) = l.eval e M := FreeRing.lift_of _ l

theorem Word.eval_rename (W : Word F σ γ α) : Word.eval e M (Word.rename c a W) = Word.eval (e.comap c a) M W := by
  refine RingHom.congr_fun (f := (Word.eval e M).comp (Word.rename c a)) (FreeRing.hom_ext fun l => ?_) W
  simp only [RingHom.comp_apply, Word.rename, FreeRing.map_of, Word.eval_of]
  cases l <;> rfl

end

section
variable (τ : F ≃ₐ[ℚ] F) (e : Env F γ α) (M : ℕ)

@[simps] noncomputable def Env.map : Env F γ α := ⟨τ * e.conj, e.cut, fun a => τ • e.const a⟩

theorem Word.eval_map (W : Word F σ γ α) : Word.eval (e.map τ) M W = (Word.eval e M W).map τ := by
  let f : F →+* F := τ.toRingEquiv.toRingHom
  have leg (s : σ) (A : Matrix (Fin M) (Fin M) F) : onLeg s (A.map f) = (onLeg s A).map f := by
    ext q p
    refine (Finset.prod_congr rfl fun l _ => ?_).trans (map_prod f _ _).symm
    split_ifs <;> simp [Matrix.one_apply]
  refine RingHom.congr_fun (g := f.mapMatrix.comp (Word.eval e M)) (FreeRing.hom_ext fun l => ?_) W
  simp only [RingHom.comp_apply, Word.eval_of]
  cases l with
  | rem s b n =>
    refine (congr_arg (onLeg s) ?_).trans (leg s _)
    ext q p
    rw [Matrix.map_apply, rem, rem, Matrix.of_apply, Matrix.of_apply, ← Polynomial.coeff_map,
      Polynomial.map_modByMonic f ((Polynomial.monic_X_sub_C _).pow _)]
    simp [f]
  | band s k k' => exact (congr_arg (onLeg s) (by ext; simp)).trans (leg s _)
  | const a =>
    simp only [Letter.eval, Matrix.smul_one_eq_diagonal]
    exact (Matrix.diagonal_map (d := fun _ => (e.const a : F)) f.map_zero).symm

end

theorem Word.exists_digits (W : Word F σ γ α) : ∃ (D C : ℕ) (S : Finset α), 0 < D ∧ ∀ (e : Env F γ α) (M : ℕ), 0 < M →
    (∀ a ∈ S, house (e.const a : F) ≤ exp M) → Digits ((D : F) ^ M) (exp (C * M)) (Word.eval e M W) := by
  classical
  induction W using FreeRing.induction_on with
  | neg_one => exact ⟨1, 0, ∅, one_pos, fun e M _ _ => by simpa using Digits.one.neg⟩
  | of l =>
    simp only [Word.eval_of]
    cases l with
    | rem s b n =>
      obtain ⟨D, hD, h⟩ := Discs.exists_denominator (Set.finite_singleton b)
      refine ⟨D ^ 2, ⌈2 * house b + 4⌉₊, ∅, by positivity, fun e M _ _ => .onLeg ?_ s⟩
      rw [Nat.cast_pow]
      refine (Discs.digits_rem (isIntegral_natCast D) (by simpa using map_isIntegral_int e.conj (h b rfl))).mono ?_
      grw [Discs.house_conj, ← Nat.le_ceil]
    | band s k k' =>
      obtain ⟨c, h⟩ := Discs.digits_band (F := F)
      refine ⟨1, ⌈c⌉₊, ∅, one_pos, fun e M _ _ => .onLeg ?_ s⟩
      rw [Nat.cast_one, one_pow]
      exact (h ..).mono (by grw [← Nat.le_ceil])
    | const a =>
      refine ⟨1, 1, {a}, one_pos, fun e M _ h => ?_⟩
      simpa [Letter.eval] using (Digits.one (κ := σ → Fin M)).smul (isIntegral_one.mul (e.const a).isIntegral_coe) (h a (by simp))
  | add V W hV hW =>
    obtain ⟨D, C, S, hD, h⟩ := hV
    obtain ⟨D', C', S', hD', h'⟩ := hW
    refine ⟨D * D', C + C' + 1, S ∪ S', by positivity, fun e M hM hS => ?_⟩
    rw [Finset.forall_mem_union] at hS
    replace h := ((h e M hM hS.1).mul_left ((isIntegral_natCast D').pow M)).mono (r' := exp ((C + C') * M)) (by gcongr; simp)
    replace h' := ((h' e M hM hS.2).mul_left ((isIntegral_natCast D).pow M)).mono (r' := exp ((C + C') * M)) (by gcongr; simp)
    rw [mul_comm] at h
    rw [map_add, Nat.cast_mul, mul_pow]
    refine (h.add h').mono ?_
    have : 2 ≤ exp M := by linarith [add_one_le_exp M, (Nat.one_le_cast (α := ℝ)).2 hM]
    push_cast
    grw [add_one_mul, exp_add, ← this, mul_two]
  | mul V W hV hW =>
    obtain ⟨D, C, S, hD, h⟩ := hV
    obtain ⟨D', C', S', hD', h'⟩ := hW
    refine ⟨D * D', C + C', S ∪ S', by positivity, fun e M hM hS => ?_⟩
    rw [Finset.forall_mem_union] at hS
    simpa [mul_pow, add_mul, exp_add] using (h e M hM hS.1).mul (h' e M hM hS.2)

theorem Env.exists_digits [Fintype κ] [Finite κ'] (W : Matrix κ' κ (Word F σ γ α)) : ∃ (D C : ℕ) (S : Finset α), 0 < D ∧
    ∀ (e : Env F γ α) (M : ℕ), 0 < M → (∀ a ∈ S, house (e.const a : F) ≤ exp M) → Digits ((D : F) ^ M) (exp (C * M)) (e.mat M W) := by
  classical
  have := Fintype.ofFinite κ'
  choose D C S hD h using fun i : κ' × κ => (W i.1 i.2).exists_digits
  refine ⟨∏ i, D i, Fintype.card κ + Finset.univ.sup C, Finset.univ.sup S, Finset.prod_pos fun i _ => hD i, fun e M hM hS => ?_⟩
  replace h i : Digits (((∏ i, D i : ℕ) : F) ^ M) (exp ((Finset.univ.sup C : ℕ) * M)) (Word.eval e M (W (Prod.fst i) i.2)) := by
    rw [Fintype.prod_eq_prod_compl_mul i, Nat.cast_mul, mul_pow]
    refine ((h i e M hM fun a ha => hS a (Finset.mem_sup.2 ⟨i, by simp, ha⟩)).mul_left ((isIntegral_natCast _).pow M)).mono ?_
    gcongr; exact Finset.le_sup (by simp)
  refine ⟨exp_nonneg _, fun q p => (h (q.1, p.1)).integral _ _, fun q => ?_⟩
  rw [Fintype.sum_prod_type, Nat.cast_add, add_mul, exp_add]
  refine (Finset.sum_le_card_nsmul _ _ _ fun j _ => (h (q.1, j)).sum_le q.2).trans ?_
  rw [nsmul_eq_mul]
  gcongr
  exact (le_mul_of_one_le_right (Nat.cast_nonneg _) (Nat.one_le_cast.2 hM)).trans (Discs.le_exp _)

end PCurvatureTheory.Hull
