import ForMathlib.CommutativeAlgebra.Affine.Domain
import ForMathlib.Elimination.Ideal.Cramer
import ForMathlib.Elimination.Variety.Noether

open MvPolynomial Set

variable {k L ι κ τ : Type*} [Field k] [Field L] [Algebra k L] [Fintype κ]

namespace Size

variable {F : Set (MvPolynomial κ k)} {φ : ι → MvPolynomial κ k} {S : Set k} {σ : GrowthScale}
    {s g : ℕ}

theorem exists_mem_smallPolysOver_aeval_eq_zero [Fintype ι] (card : Fintype.card κ ≤ σ.dim s)
    (card_eq : Fintype.card ι = Fintype.card κ + 1) (hφ : ∀ i, φ i ∈ smallPolysOver (σ s) S κ) :
    ∃ R ∈ smallPolysOver (σ (s + 8)) S ι, R ≠ 0 ∧ aeval φ R = 0 := by
  obtain ⟨W, ne, degree, root⟩ :=
    perron_exists_relation_totalDegree_le (σ.one_le s) (totalDegree_le_of_mem_smallPolysOver <|
      hφ ·) card_eq
  have few : Fintype.card ι ≤ σ.dim (s + 1) :=
    card_eq ▸ σ.add_le_dim card (one_le_two.trans (σ.two_le_dim s))
  replace degree : W.totalDegree ≤ σ (s + 2) :=
    degree.trans (σ.mul_le (card_eq ▸ σ.le_size_of_le_dim few le_rfl)
      (σ.pow_le_size_succ_of_le_dim le_rfl card))
  replace few : Fintype.card ι ≤ σ.dim (s + 2) := σ.le_dim_of_level_le few (s + 1).le_succ
  have values (m) (hm : m ∈ W.support) :
      aeval φ (monomial m (1 : k)) ∈ smallPolysOver (σ (s + 4)) S κ :=
    mem_smallPolyValues_trans (aeval_monomial_mem_smallPolyValues subset_rfl degree hm)
      (range_subset_iff.2 fun i ↦ mem_smallPolyValues_of_le (hφ i) le_self_add)
  have cramer : HasSmallLinearRelations (σ (s + 4)) (smallPolyValues (σ (s + 6)) S)
      (smallPolysOver (σ (s + 4)) S κ) :=
    hasSmallLinearRelations_smallPolysOver (σ.two_mul_sq_le _)
  have spanned : W ∈ Submodule.span k
      {R ∈ smallPolysOver (σ (s + 8)) S ι | R.support ⊆ W.support ∧ aeval φ R = 0} :=
    cramer.mem_span_smallPolysOver (L := (aeval φ).toLinearMap) (by omega) few degree values root
  obtain ⟨R, ⟨small, -, zero⟩, R_ne⟩ := Submodule.exists_apply_ne_zero_of_mem_span spanned .id ne
  exact ⟨R, small, R_ne, zero⟩

theorem exists_eq_X_pow_mul {R : Type*} [CommRing R] {S : Set R} {W : MvPolynomial (Option τ) R}
    (hW : W ∈ smallPolysOver g S (Option τ)) (ne : W ≠ 0) : ∃ Q ∈ smallPolysOver g S τ, Q ≠ 0 ∧
      ∃ n : ℕ, ∃ U, W = X none ^ n * (X none * U + rename some Q) := by
  let e := optionEquivLeft R τ
  have small : e W ∈ smallPolyValues g (insert .X (.C '' (C '' S ∪ range X))) := by
    refine map_mem_smallPolyValues _ ?_ hW
    rintro _ (⟨c, hc, rfl⟩ | ⟨_ | i, rfl⟩) <;> simp [e, *]
  obtain ⟨n, V, eq, V_ne⟩ : ∃ n : ℕ, ∃ V, e W = .X ^ n * V ∧ V.coeff 0 ≠ 0 :=
    ⟨_, by simpa [Polynomial.X_dvd_iff] using
      (e W).exists_eq_pow_rootMultiplicity_mul_and_not_dvd (by simpa) 0⟩
  have coeff_mem : V.coeff 0 ∈ smallPolysOver g S τ := by
    simpa [eq, Polynomial.coeff_X_pow_mul'] using! polynomial_coeff_mem_smallPolyValues small n
  exact ⟨V.coeff 0, coeff_mem, V_ne, n, e.symm V.divX, calc W
    _ = e.symm (.X ^ n * (.X * V.divX + .C (V.coeff 0))) := by simp [← eq]
    _ = _ := by simp [e, optionEquivLeft_symm_apply, -Polynomial.X_mul_divX_add]⟩

section Relation

variable [Fintype τ] (card : Fintype.card κ ≤ σ.dim s) {l : List (MvPolynomial κ k)}
  (hl : ∀ f ∈ l, f ∈ smallPolysOver (σ s) S κ)
  (card_eq : Fintype.card τ + l.length = Fintype.card κ + 1)
include card hl card_eq

theorem exists_forall_isIteratedSection {t : τ → MvPolynomial κ k}
    (ht : ∀ i, t i ∈ smallPolysOver (σ s) S κ) : ∃ Δ ∈ smallPolysOver (σ (s + 8)) S τ, Δ ≠ 0 ∧
      ∀ q : Ideal _, q.IsIteratedSection l → aeval t Δ ∈ q := by
  induction l generalizing τ with
  | nil =>
    obtain ⟨W, small, ne, root⟩ := exists_mem_smallPolysOver_aeval_eq_zero card card_eq ht
    exact ⟨W, small, ne, fun q _ ↦ mem_of_eq_of_mem root q.zero_mem⟩
  | cons f l ih =>
  obtain ⟨hf, hl⟩ := List.forall_mem_cons.1 hl
  obtain ⟨W, small, ne, vanishes⟩ :=
    ih hl (by simpa [add_assoc, add_comm 1]) (t := (Option.elim · f t)) (Option.rec hf ht)
  obtain ⟨Q, Q_small, Q_ne, n, U, rfl⟩ := exists_eq_X_pow_mul small ne
  refine ⟨Q, Q_small, Q_ne, fun q (.cons (p := p) cut prime le notMem mem) ↦ ?_⟩
  let u := aeval (·.elim f t) U
  have product : f ^ n * (f * u + aeval t Q) ∈ p := by
    simpa [aeval_rename, -aeval_eq_bind₁] using! vanishes p cut
  have quotient : f * u + aeval t Q ∈ p :=
    (prime.mem_or_mem product).resolve_left (mt (prime.mem_of_pow_mem n) notMem)
  exact (q.add_mem_iff_right (q.mul_mem_right u mem)).1 (le quotient)

variable (L) in
theorem exists_forall_aeval_comp_eq_zero (e : τ → κ) : ∃ Δ ∈ smallPolysOver (σ (s + 8)) S τ, Δ ≠ 0 ∧
    ∀ w : κ → L, (RingHom.ker (aeval w)).IsIteratedSection l → aeval (w ∘ e) Δ = 0 := by
  obtain ⟨Δ, small, ne, vanishes⟩ := exists_forall_isIteratedSection card hl card_eq (t := X ∘ e)
    fun _ ↦ mem_smallPolyValues_of_mem (by simp)
  refine ⟨Δ, small, ne, fun w cut ↦ ?_⟩
  simpa [comp_aeval_apply, -aeval_eq_bind₁] using! vanishes _ cut

end Relation

omit [Fintype κ] in
theorem exists_isIteratedSection_of_mem_smallRoots {A : Type*} [CommRing A] [IsDomain A]
    [Algebra k A] {w : κ → A} (ρ : κ → ℕ) (U : Finset κ)
    (roots : ∀ i ∈ U, w i ∈ smallRoots g (algebraMap k A '' S ∪ w '' {j | ρ j < ρ i})) :
    ∃ l : List (MvPolynomial κ k), l.length = U.card ∧ (∀ f ∈ l, f ∈ smallPolysOver g S κ) ∧
      (RingHom.ker (aeval w)).IsIteratedSection l := by
  classical
  induction U using Finset.induction_on_max_value ρ generalizing A with
  | empty => exact ⟨[], rfl, by simp, .nil _⟩
  | insert i U notMem largest ih =>
  let w' := Function.update (Polynomial.C ∘ w) i .X
  let S' := algebraMap k (Polynomial A) '' S
  have lower {j} (le : ρ j ≤ ρ i) :
      .C '' (algebraMap k A '' S ∪ w '' {m | ρ m < ρ j}) = S' ∪ w' '' {m | ρ m < ρ j} := by
    rw [image_union, image_image, image_image]
    exact congrArg _ (image_congr (by grind))
  have others (j) (hj : j ∈ U) : w' j ∈ smallRoots g (S' ∪ w' '' {m | ρ m < ρ j}) := by
    rw [← lower (largest j hj), show w' j = .C (w j) by grind]
    exact (map_mem_smallRoots_iff Polynomial.C_injective).2 (roots j (by simp [hj]))
  obtain ⟨l, length, small, cut : (RingHom.ker (aeval w')).IsIteratedSection l⟩ := ih others
  obtain ⟨P, hP, ne, root⟩ := roots i (by simp)
  have P_mem : P ∈ smallPolyValues g (S' ∪ range w') := by
    refine smallPolyValues_mono le_rfl (insert_subset ?_ ?_) hP
    · exact .inr ⟨i, by simp [w']⟩
    · grw [lower le_rfl, image_subset_range w']
  obtain ⟨f, hf, rfl : aeval w' f = P⟩ := mem_smallPolyValues_iff_exists_aeval.1 P_mem
  have value (Q : MvPolynomial κ k) : aeval w Q = (aeval w' Q).eval (w i) := by
    simpa [w', Function.apply_update fun _ ↦ Polynomial.eval (w i)] using
      (comp_aeval_apply w' ((Polynomial.aeval (R := A) (w i)).restrictScalars k) Q).symm
  have le : RingHom.ker (aeval (R := k) w') ≤ RingHom.ker (aeval w) := fun Q ↦ by
    simp +contextual [value]
  exact ⟨f :: l, by simp [length, notMem], List.forall_mem_cons.2 ⟨hf, small⟩,
    cut.cons (RingHom.ker_isPrime _) le ne ((value f).trans root)⟩

variable {w : κ → L} {T : Set κ} [Fintype T]
  (algebraic : ∀ i, IsAlgebraic (Algebra.adjoin k (range fun j : T ↦ w j)) (w i))
include algebraic

end Size
