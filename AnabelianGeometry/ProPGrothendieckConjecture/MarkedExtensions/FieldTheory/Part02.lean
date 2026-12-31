import AnabelianGeometry.ProPGrothendieckConjecture.MarkedExtensions.PowerValueStatements
import AnabelianGeometry.ProPGrothendieckConjecture.CurvesBelowTowers.FieldsBelowCurve

noncomputable section
namespace ProPGrothendieck.MarkedExtensions₂
open Multiplicative WithZero Module Submodule
open IntermediateField in
theorem finiteDimensional_adjoin_of_trdeg_eq_one {k L : Type} [Field k] [Field L] [Algebra k L] (fg : (⊤ : IntermediateField k L).FG) (h : Algebra.trdeg k L = 1) {t : L} (ht : Transcendental k t) : FiniteDimensional k⟮t⟯ L := by
  have := isAlgebraic_of_trdeg_eq_one_of_trdeg_ne_zero h k⟮t⟯ (trdeg_ne_zero_iff.2 ⟨⟨AdjoinSimple.gen k t, fun h => ht (IntermediateField.isAlgebraic_iff.1 h)⟩⟩)
  have := fg_top_iff.1 fg
  have := Algebra.EssFiniteType.of_comp k k⟮t⟯ L
  exact Algebra.finite_of_essFiniteType_of_isAlgebraic
theorem r2_holds : R2 := by
  intro k L I _ _ _ _ v ⟨⟨P⟩, c1, c2, _, c3, c, c4⟩
  classical
  have me : ∀ (D : I →₀ ℤ) a, a ∈ RiemannRochSpace₂ k v D ↔ ∀ x, v x a ≤ exp (D x) := fun D a => ⟨fun h x => span_induction (fun _ h => h x) (by simp) (fun _ _ _ _ => (v x).map_add_le)
    (fun t a _ h => by rw [Algebra.smul_def, map_mul]; exact (mul_le_of_le_one_left' (c1 x t)).trans h) h, fun h => subset_span h⟩
  have dg : ∀ D E : I →₀ ℤ, D ≤ E → D.degree ≤ E.degree := fun D E h => sub_nonneg.1 (map_sub Finsupp.degree E D ▸ Finset.sum_nonneg fun x _ => sub_nonneg.2 (h x))
  have bt : ∀ D : I →₀ ℤ, D.degree < 0 → RiemannRochSpace₂ k v D = ⊥ := fun D h => eq_bot_iff.2 fun a m => by_contra fun z => by
    obtain ⟨E, e1, e2⟩ := c3 a z
    exact h.not_ge (e2 ▸ dg E D fun x => exp_le_exp.1 (e1 x ▸ (me D a).1 m x))
  have lo : ∀ (D : I →₀ ℤ) x, ∀ a ∈ RiemannRochSpace₂ k v (D + .single x 1), v x a ≠ exp (D x + 1) → a ∈ RiemannRochSpace₂ k v D := fun D x a m h => (me D a).2 fun y => by
    have := (me _ a).1 m y
    by_cases e : y = x
    · subst e
      rw [Finsupp.add_apply, Finsupp.single_eq_same] at this
      by_cases z : v y a = 0
      · simp [z]
      rw [← exp_log z, exp_le_exp] at this ⊢
      rw [← exp_log z, exp_injective.ne_iff] at h
      omega
    · simpa [e] using this
  have st : ∀ (D : I →₀ ℤ) x, Module.Finite k (RiemannRochSpace₂ k v D) → Module.Finite k (RiemannRochSpace₂ k v (D + .single x 1)) ∧ finrank k (RiemannRochSpace₂ k v (D + .single x 1)) ≤ finrank k (RiemannRochSpace₂ k v D) + 1 := fun D x f => by
    obtain ⟨a, h⟩ : ∃ a, RiemannRochSpace₂ k v (D + .single x 1) ≤ RiemannRochSpace₂ k v D ⊔ span k {a} := by
      by_cases h : ∃ a ∈ RiemannRochSpace₂ k v (D + .single x 1), v x a = exp (D x + 1)
      · obtain ⟨a, m, h⟩ := h
        have z : a ≠ 0 := by rintro rfl; exact exp_ne_zero (h.symm.trans (map_zero _))
        refine ⟨a, fun b n => ?_⟩
        obtain ⟨t, e⟩ := c2 x (b / a) (by rw [map_div₀, h]; exact div_le_one_of_le₀ (by simpa using (me _ b).1 n x) zero_le)
        refine mem_sup.2 ⟨b - t • a, lo D x _ (sub_mem n (smul_mem _ t m)) ?_, _, mem_span_singleton.2 ⟨t, rfl⟩, sub_add_cancel _ _⟩
        rw [show b - t • a = (b / a - algebraMap k L t) * a by rw [Algebra.smul_def]; field_simp, map_mul, h]
        exact fun u => e.ne (mul_eq_right₀ exp_ne_zero |>.1 u)
      · exact ⟨0, fun b n => mem_sup_left (lo D x b n fun e => h ⟨b, n, e⟩)⟩
    exact ⟨finiteDimensional_of_le h, (finrank_mono h).trans ((finrank_add_le_finrank_add_finrank _ _).trans (by simpa using finrank_span_le_card (R := k) {a}))⟩
  have up : ∀ (n : ℕ) (D E : I →₀ ℤ), D ≤ E → E.degree = D.degree + n → Module.Finite k (RiemannRochSpace₂ k v D) → Module.Finite k (RiemannRochSpace₂ k v E) ∧ finrank k (RiemannRochSpace₂ k v E) ≤ finrank k (RiemannRochSpace₂ k v D) + n := fun n => by
    induction n using Nat.strong_induction_on with | _ n ih =>
    intro D E h e f
    obtain rfl | u := h.eq_or_lt
    · exact ⟨f, le_self_add⟩
    obtain ⟨x, u⟩ := (Finsupp.lt_def.1 u).2
    have h' : D + .single x 1 ≤ E := fun y => by by_cases e : y = x <;> simp [e, h y, u]
    have := dg _ _ h'
    rw [map_add, Finsupp.degree_single] at this
    obtain ⟨a, b⟩ := ih (n - 1) (by omega) _ E h' (by rw [map_add, Finsupp.degree_single]; omega) (st D x f).1
    exact ⟨a, by have := (st D x f).2; omega⟩
  have fi : ∀ D, Module.Finite k (RiemannRochSpace₂ k v D) := fun D => (up (D.degree.toNat + 1) (D - .single P (D.degree.toNat + 1)) D (sub_le_self _ (Finsupp.single_nonneg.2 (by omega))) (by simp)
    (by rw [bt _ (by rw [map_sub, Finsupp.degree_single]; omega)]; infer_instance)).1
  obtain ⟨_, ⟨D₀, rfl⟩, mx⟩ := Int.exists_greatest_of_bdd (P := fun z => ∃ D : I →₀ ℤ, z = D.degree - finrank k (RiemannRochSpace₂ k v D)) ⟨c, by rintro _ ⟨D, rfl⟩; have := c4 D; omega⟩ ⟨_, 0, rfl⟩
  have big : ∀ D : I →₀ ℤ, D₀.degree + c < D.degree → D₀.degree - finrank k (RiemannRochSpace₂ k v D₀) ≤ D.degree - finrank k (RiemannRochSpace₂ k v D) := fun D h => by
    obtain ⟨a, m, z⟩ := exists_mem_ne_zero_of_ne_bot (p := RiemannRochSpace₂ k v (D - D₀)) fun e => by have := c4 (D - D₀); rw [e, map_sub, finrank_bot] at this; omega
    obtain ⟨E, e1, e2⟩ := c3 a z
    have h' : D₀ ≤ D - E := le_sub_comm.1 fun x => exp_le_exp.1 (e1 x ▸ (me _ a).1 m x)
    have d := dg _ _ h'
    have := (up ((D - E).degree - D₀.degree).toNat _ _ h' (by omega) (fi _)).2
    have := fi (D - E)
    have := LinearMap.finrank_le_finrank_of_injective (f := (LinearMap.mulRight k a⁻¹).restrict (p := RiemannRochSpace₂ k v D) (q := RiemannRochSpace₂ k v (D - E)) fun b n => (me _ _).2 fun x => by
      simpa [e1, div_eq_mul_inv] using (me _ b).1 n x) fun _ _ e => Subtype.ext (mul_left_injective₀ (inv_ne_zero z) (congrArg Subtype.val e))
    rw [map_sub] at *; omega
  have ex : ∀ D : I →₀ ℤ, D₀.degree + c + 2 ≤ D.degree → ∀ x, ∃ a ∈ RiemannRochSpace₂ k v D, v x a = exp (D x) := fun D h x => by
    obtain ⟨D, rfl⟩ := add_right_surjective (.single x 1) D
    by_contra! u
    have := fi D
    have := finrank_mono (R := k) fun a m => lo D x a m (by simpa using u a m)
    have := mx _ ⟨D + .single x 1, rfl⟩
    simp only [map_add, Finsupp.degree_single] at h this
    have := big D (by omega)
    omega
  refine ⟨?_, fun D => ⟨fi D, me D, bt D, fun x => (st D x (fi D)).2⟩, _, ex⟩
  obtain ⟨b, -, hb⟩ := ex (.single P ((D₀.degree + c + 2).toNat + 1)) (by rw [Finsupp.degree_single]; omega) P
  have b1 : ∀ t, 1 < v P (b - algebraMap k L t) := fun t => by
    have : 1 < v P b := by rw [hb, ← exp_zero, exp_lt_exp, Finsupp.single_eq_same]; omega
    rwa [(v P).map_sub_eq_of_lt_left ((c1 P t).trans_lt this)]
  choose y hy using fun t => show ∃ y, v y (b - algebraMap k L t) < 1 by
    by_contra! u
    obtain ⟨E, e1, e2⟩ := c3 (b - algebraMap k L t) fun e => by simpa [e] using b1 t
    have := dg (.single P 1) E fun x => by
      have h1 := u x; have h2 := b1 t
      rw [e1, ← exp_zero] at h1 h2
      by_cases e : x = P
      · simpa [e] using Int.add_one_le_iff.2 (exp_lt_exp.1 h2)
      · simpa [e] using exp_le_exp.1 h1
    simp [e2] at this
  refine .of_injective y fun s t e => by_contra fun u => ?_
  have := mul_lt_one_of_lt_of_le ((v (y t)).map_sub_lt (e ▸ hy s) (hy t)) (c1 (y t) (t - s)⁻¹)
  rw [sub_sub_sub_cancel_left, ← map_sub, ← map_mul, ← map_mul, mul_inv_cancel₀ (sub_ne_zero.2 (Ne.symm u))] at this
  simp at this
end ProPGrothendieck.MarkedExtensions₂
