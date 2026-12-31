import GaussianModel.FormsAsCovers.MainTheorem.Tempered.Defs
import GaussianModel.FormsAsCovers.FormsAtInfinity.Smoothing.CartanBound
import GaussianModel.QuaternionForms.Complements.Fields.Examples.SmithForm

noncomputable section

namespace FormsAsCovers.Summit.Tempered

open Infinity Finset Real
open Newton (invertibles times IsModerate)
open Capelli (Mat)
open Matrix (of)
open scoped MatrixGroups

variable {n k i : ℕ} {σ K B : ℝ} {g g' : Mat n} {m m' : ℕ → ℝ}

theorem minors_nonneg : 0 ≤ minors i g := norm_nonneg _

theorem harish_nonneg : 0 ≤ harish σ g := by unfold harish minors; positivity

theorem minors_le (p : 0 ≤ K) : minors i g ≤ K ↔ ∀ a b : Fin i → Fin n, ‖((of g).submatrix a b).det‖ ≤ K := by
  simp only [minors, pi_norm_le_iff_of_nonneg p]

theorem le_minors (g : Mat n) (a b : Fin i → Fin n) : ‖((of g).submatrix a b).det‖ ≤ minors i g := (minors_le minors_nonneg).1 le_rfl a b

theorem minors_left {h : Matrix (Fin n) (Fin n) ℂ} (p : 0 ≤ B) (l : ∀ a b, ‖h a b‖ ≤ B) (e : of g' = h * of g) : minors i g' ≤ (n * B) ^ i * minors i g := by
  refine (minors_le (mul_nonneg (by positivity) minors_nonneg)).2 fun a b => ?_
  have : ((of g').submatrix a b).det = ∑ f : Fin i → Fin n, (∏ s, h (a s) (f s)) • ((of g).submatrix f b).det := by
    rw [show (of g').submatrix a b = fun s => ∑ j, h (a s) j • fun t => g j (b t) by ext; simp [e, Matrix.mul_apply]]
    exact (Matrix.detRowAlternating.toMultilinearMap.map_sum _).trans (sum_congr rfl fun _ _ => MultilinearMap.map_smul_univ ..)
  rw [this]
  exact (norm_sum_le_of_le _ fun f _ => norm_mul_le_of_le ((norm_prod ..).trans_le (prod_le_prod₀ (by simp) fun s _ => l _ _)) (le_minors g f b)).trans_eq
    (by simp [mul_pow, mul_assoc])

theorem minors_transpose (g : Mat n) : minors i (fun a b => g b a) ≤ minors i g :=
  (minors_le minors_nonneg).2 fun a b => (congrArg _ (Matrix.det_transpose _)).trans_le (le_minors g b a)

theorem minors_mul {h h' : Matrix (Fin n) (Fin n) ℂ} (p : 0 ≤ B) (l : ∀ a b, ‖h a b‖ ≤ B) (l' : ∀ a b, ‖h' a b‖ ≤ B) (e : of g' = h * of g * h') (le : i ≤ n) :
    minors i g' ≤ (1 + n * B) ^ (2 * n) * minors i g := by
  have := minors_nonneg (i := i) (g := g)
  grw [minors_left p l (g := fun a b => (of g * h') a b) (e.trans (mul_assoc ..)), minors_transpose fun a b => (of g * h') b a,
    minors_left (h := h'.transpose) (g := fun a b => g b a) (g' := fun a b => (of g * h') b a) p (fun a b => l' b a) (Matrix.transpose_mul (of g) h'),
    minors_transpose g, ← mul_assoc, ← pow_add]
  gcongr ?_ * _
  exact (pow_le_pow_left₀ (by positivity) (le_add_of_nonneg_left zero_le_one) _).trans (pow_le_pow_right₀ (le_add_of_nonneg_right (by positivity)) (by omega))

theorem minors_diagonal {a : ℕ → ℝ} (pos : ∀ i, 0 < a i) (anti : Antitone a) (le : i ≤ n) (e : of g = .diagonal fun j : Fin n => (a j : ℂ)) :
    ∏ j ∈ range i, a j ≤ minors i g ∧ minors i g ≤ n.factorial * ∏ j ∈ range i, a j := by
  have p (s) := (prod_pos (s := s) fun j _ => pos j).le
  constructor
  · simpa [e, Matrix.submatrix_diagonal _ _ (Fin.castLE_injective le), abs_of_pos (pos _), prod_range] using le_minors g (Fin.castLE le) (Fin.castLE le)
  refine (minors_le (mul_nonneg (by simp) (p _))).2 fun r c => ?_
  by_cases! inj : ¬r.Injective
  · obtain ⟨s, t, same, ne⟩ := Function.not_injective_iff.1 inj
    rw [Matrix.det_zero_of_row_eq ne (by ext; simp [same]), norm_zero]; exact mul_nonneg (by simp) (p _)
  have top (s : Finset ℕ) : ∏ j ∈ s, a j ≤ ∏ j ∈ range #s, a j := by
    induction s using Finset.induction_on_max with
    | empty => rfl
    | insert j s lt ih =>
      have no : j ∉ s := fun m => (lt j m).false
      rw [prod_insert no, card_insert_of_notMem no, prod_range_succ_comm]
      exact mul_le_mul (anti (by simpa using card_le_card (t := range j) fun x m => mem_range.2 (lt x m))) ih (p _) (pos _).le
  replace inj := Fin.val_injective.comp inj
  rw [show (of g).submatrix r c = of fun s t => (a (r s) : ℂ) * (1 : Matrix (Fin n) (Fin n) ℂ).submatrix r c s t by
    rw [e]; ext; simp [Matrix.diagonal_apply, Matrix.one_apply], Matrix.det_mul_column, mul_comm]
  refine norm_mul_le_of_le ((Matrix.det_le (abv := NormedField.toAbsoluteValue ℂ) (x := 1) fun s t => ?_).trans (by simpa using Nat.factorial_le le)) ?_
  · rw [Matrix.submatrix_apply, Matrix.one_apply]; split_ifs <;> simp
  · have := top (univ.image (Fin.val ∘ r))
    rw [prod_image inj.injOn, card_image_of_injective _ inj] at this
    simpa [abs_of_pos (pos _)] using this

theorem minors_pos (h : g ∈ invertibles n) (le : i ≤ n) : 0 < minors i g := by
  have one := (minors_diagonal (a := 1) (g := of.symm 1) (by simp) antitone_const le (by simp)).1
  let G : Mat n := fun a b => (of g)⁻¹ a b
  exact pos_of_mul_pos_right (lt_of_lt_of_le (by simp) (one.trans (minors_left (h := (of g)⁻¹) (g := g) (norm_nonneg G)
    (fun a b => (norm_le_pi_norm (G a) b).trans (norm_le_pi_norm G a)) (Matrix.nonsing_inv_mul _ (Ne.isUnit h)).symm))) (by positivity)

def shape (σ : ℝ) (n : ℕ) (m : ℕ → ℝ) : ℝ := (m (n / 2) * m (n - n / 2)) ^ (2 * σ) / ∏ i ∈ range n, m i ^ 2

theorem shape_le (o : 0 ≤ σ) (pK : 0 < K) (pos : ∀ i ≤ n, 0 < m i) (h : ∀ i ≤ n, m' i ≤ K * m i ∧ m i ≤ K * m' i) :
    shape σ n m' ≤ (K * K) ^ (2 * σ) * (K ^ 2) ^ n * shape σ n m := by
  have pos' i l : 0 < m' i := pos_of_mul_pos_right ((pos i l).trans_le (h i l).2) pK.le
  have a := n.div_le_self 2; have b := n.sub_le (n / 2)
  have := pos _ a; have := pos _ b; have := pos' _ a; have := pos' _ b
  calc _ ≤ (K * m (n / 2) * (K * m (n - n / 2))) ^ (2 * σ) / ∏ i ∈ range n, (m i / K) ^ 2 :=
        div_le_div₀ (by positivity) (by gcongr; exacts [(h _ a).1, (h _ b).1]) (prod_pos fun i l => by have := pos i (mem_range_le l); positivity)
          (prod_le_prod₀ (fun _ _ => sq_nonneg _) fun i l => pow_le_pow_left₀ (div_pos (pos i (mem_range_le l)) pK).le ((div_le_iff₀' pK).2 (h i (mem_range_le l)).2) 2)
    _ = _ := by
        rw [mul_mul_mul_comm, mul_rpow (by positivity) (by positivity)]
        simp only [div_pow, prod_div_distrib, prod_const, card_range, shape, div_div_eq_mul_div]; ring

variable (n) in
theorem exists_harish_le (o : 0 ≤ σ) : ∃ N : ℕ, ∀ B ≥ 0, ∀ h h' : GL (Fin n) ℂ, (∀ a b, (‖h.1 a b‖ ≤ B ∧ ‖h⁻¹.1 a b‖ ≤ B) ∧ ‖h'.1 a b‖ ≤ B ∧ ‖h'⁻¹.1 a b‖ ≤ B) →
    ∀ g ∈ invertibles n, ∀ g', of g' = h.1 * of g * h'.1 → harish σ g' ≤ (1 + n * B) ^ N * harish σ g := by
  refine ⟨4 * n * (⌈2 * σ⌉₊ + n), fun B p h h' l g mem g' e => (shape_le o (K := (1 + n * B) ^ (2 * n)) (by positivity) (fun _ => minors_pos mem) fun i le =>
    ⟨minors_mul p (l · · |>.1.1) (l · · |>.2.1) e le, minors_mul (g := g') p (l · · |>.1.2) (l · · |>.2.2) (by simp [e, mul_assoc, -Matrix.coe_units_inv]) le⟩).trans
      (mul_le_mul_of_nonneg_right ?_ harish_nonneg)⟩
  have one : 1 ≤ (1 + n * B) ^ (2 * n) := one_le_pow₀ (le_add_of_nonneg_right (by positivity))
  grw [rpow_le_rpow_of_exponent_le (one_le_mul_of_one_le_of_one_le one one) (Nat.le_ceil _), rpow_natCast]
  generalize 1 + n * B = x; apply le_of_eq; ring

theorem entry_le (g : Mat n) (a b) : ‖g a b‖ ≤ ‖g‖ := (norm_le_pi_norm (g a) b).trans (norm_le_pi_norm g a)

theorem inv_entry_le (g : Mat n) (a b) : ‖(of g)⁻¹ a b‖ ≤ n.factorial * (1 + ‖g‖ + ‖(of g).det‖⁻¹) ^ (n + 1) := by
  have p : 0 ≤ ‖(of g).det‖⁻¹ := by positivity
  rw [Matrix.inv_def, Matrix.smul_apply, Matrix.adjugate_apply, Ring.inverse_eq_inv, pow_succ', mul_left_comm]
  refine norm_mul_le_of_le (by rw [norm_inv]; linarith [norm_nonneg g]) ((Matrix.det_le (abv := NormedField.toAbsoluteValue ℂ)
    (x := 1 + ‖g‖ + ‖(of g).det‖⁻¹) fun s t => ?_).trans_eq (by simp))
  change ‖(_ : ℂ)‖ ≤ _
  rw [Matrix.updateRow_apply, Pi.single_apply]; split_ifs <;> simp only [norm_one, norm_zero, Matrix.of_apply] <;> linarith [norm_nonneg g, entry_le g s t]

theorem harish_moderate (o : 0 ≤ σ) : ∃ N, IsModerate N (harish (n := n) σ) := by
  obtain ⟨N, le⟩ := exists_harish_le n o
  refine ⟨(n + 1) * N, fun _ => harish_nonneg, (1 + n * n.factorial) ^ N, fun h mh g mg => ?_⟩
  have inv := inv_entry_le h
  have big : 1 + ‖h‖ ≤ 1 + ‖h‖ + ‖(of h).det‖⁻¹ := by simp
  generalize 1 + ‖h‖ + ‖(of h).det‖⁻¹ = R at inv big
  have one : 1 ≤ R := by linarith [norm_nonneg h]
  have top : R ≤ n.factorial * R ^ (n + 1) := (le_self_pow₀ one (by simp)).trans (le_mul_of_one_le_left (by positivity) (Nat.one_le_cast.2 n.factorial_pos))
  have unit a b : ‖(1 : Matrix (Fin n) (Fin n) ℂ) a b‖ ≤ n.factorial * R ^ (n + 1) := (one.trans top).trans' (by rw [Matrix.one_apply]; split_ifs <;> simp)
  refine (le _ (by positivity) (.mkOfDetNeZero (of h) mh) 1 (fun a b => ⟨⟨(entry_le h a b).trans (by linarith), by simpa using! inv a b⟩, unit a b, unit a b⟩) g mg
    (times h g) (mul_one _).symm).trans (mul_le_mul_of_nonneg_right ?_ harish_nonneg)
  rw [pow_mul, ← mul_pow]; gcongr ?_ ^ _; linarith [one_le_pow₀ (n := n + 1) one]

def boundedDeterminantSet (n : ℕ) (M : ℝ) : Set (Mat n) := {g | g ∈ invertibles n ∧ ‖(of g).det‖ ≤ M ∧ ‖(of g).det‖⁻¹ ≤ M}

theorem exists_subset_slab_of_isCompact {S : Set (Mat n)} (c : IsCompact S) (sub : S ⊆ invertibles n) : ∃ M, S ⊆ boundedDeterminantSet n M :=
  have d := (Continuous.matrix_det (A := of (m := Fin n) (α := ℂ)) continuous_id).continuousOn (s := S)
  let ⟨M, h⟩ := c.exists_bound_of_continuousOn (d.prodMk (d.inv₀ sub)); ⟨M, fun g m => ⟨sub m, by simpa using h g m⟩⟩

variable (n) in
theorem exists_isCompact_forall_boundedDeterminantSet [NeZero n] (M : ℝ) : ∃ S ⊆ invertibles n, IsCompact S ∧ ∀ g ∈ boundedDeterminantSet n M, ∃ γ : SL(n, ℂ), (∃ h ∈ S, times h (γ · ·) = g) ∧ ∃ h ∈ S, times h g = (γ · ·) := by
  let d (z : ℂ) : Mat n := fun i j => Matrix.diagonal (fun i : Fin n => if i = 0 then z else 1) i j
  have od z : of (d z) = .diagonal fun i : Fin n => if i = 0 then z else 1 := rfl
  have det z : (of (d z)).det = z := by simp [od]
  refine ⟨d '' (Metric.closedBall 0 M ∩ {z | 1 ≤ M * ‖z‖}), Set.image_subset_iff.2 fun z m => (det z).trans_ne (by rintro rfl; norm_num at m),
    ((isCompact_closedBall _ _).inter_right (isClosed_le (by fun_prop) (by fun_prop))).image (Continuous.matrix_diagonal (continuous_pi fun i => by split_ifs <;> fun_prop)),
    fun g ⟨ne, a, b⟩ => ?_⟩
  have mem {z : ℂ} (ne : z ≠ 0) (a : ‖z‖ ≤ M) (b : ‖z‖⁻¹ ≤ M) : d z ∈ d '' (Metric.closedBall 0 M ∩ {z | 1 ≤ M * ‖z‖}) :=
    ⟨z, ⟨by simpa, (inv_le_iff_one_le_mul₀ (norm_pos_iff.2 ne)).1 b⟩, rfl⟩
  replace ne : (of g).det ≠ 0 := ne
  refine ⟨⟨of (d (of g).det⁻¹) * of g, by rw [Matrix.det_mul, det, inv_mul_cancel₀ ne]⟩, ⟨_, mem ne a b, ?_⟩, _, mem (inv_ne_zero ne) (by simpa) (by simpa), rfl⟩
  change of (d _) * (of (d _) * of g) = of g
  simp only [← mul_assoc, od, Matrix.diagonal_mul_diagonal]; simp +contextual [ne]

end FormsAsCovers.Summit.Tempered
