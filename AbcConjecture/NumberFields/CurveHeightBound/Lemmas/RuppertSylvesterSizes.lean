import AbcConjecture.NumberFields.CurveHeightBound.Lemmas.IrreducibilityStatements

noncomputable section
namespace AbcNumberFields.D
open Polynomial NumberField

variable {F : Type} [Field F] [NumberField F]

private theorem house_coe_nonneg' (x : 𝓞 F) : 0 ≤ house (x : F) := by
  unfold house
  exact norm_nonneg _

private theorem house_coe_zero' : house ((0 : 𝓞 F) : F) = 0 := by
  rw [show ((0 : 𝓞 F) : F) = 0 from map_zero (algebraMap (𝓞 F) F)]
  unfold house
  simp

private theorem house_coe_add_le' (x y : 𝓞 F) : house ((x + y : 𝓞 F) : F) ≤ house (x : F) + house (y : F) := by
  rw [show ((x + y : 𝓞 F) : F) = (x : F) + (y : F) from map_add (algebraMap (𝓞 F) F) x y]
  unfold house
  rw [map_add]
  exact norm_add_le _ _

private theorem house_coe_mul_le' (x y : 𝓞 F) : house ((x * y : 𝓞 F) : F) ≤ house (x : F) * house (y : F) := by
  rw [show ((x * y : 𝓞 F) : F) = (x : F) * (y : F) from map_mul (algebraMap (𝓞 F) F) x y]
  unfold house
  rw [map_mul]
  exact norm_mul_le _ _

private theorem house_coe_neg' (x : 𝓞 F) : house ((-x : 𝓞 F) : F) = house (x : F) := by
  rw [show ((-x : 𝓞 F) : F) = -(x : F) from map_neg (algebraMap (𝓞 F) F) x]
  unfold house
  rw [map_neg, norm_neg]

private theorem house_coe_sum_le {ι : Type} (s : Finset ι) (f : ι → 𝓞 F) :
    house (((∑ i ∈ s, f i : 𝓞 F)) : F) ≤ ∑ i ∈ s, house ((f i : 𝓞 F) : F) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; rw [house_coe_zero']
  | insert x s hx ih =>
    rw [Finset.sum_insert hx, Finset.sum_insert hx]
    exact (house_coe_add_le' _ _).trans (by linarith)

def CoeffBound (P : (𝓞 F)[X][X]) (B : ℝ) : Prop := ∀ e : ℕ × ℕ, house ((coeffAt P e : 𝓞 F) : F) ≤ B

theorem CoeffBound.mono {P : (𝓞 F)[X][X]} {B B' : ℝ} (h : CoeffBound P B) (hB : B ≤ B') : CoeffBound P B' :=
  fun e => (h e).trans hB

theorem CoeffBound.nonneg {P : (𝓞 F)[X][X]} {B : ℝ} (h : CoeffBound P B) : 0 ≤ B :=
  (house_coe_nonneg' _).trans (h (0, 0))

theorem CoeffBound.add {P Q : (𝓞 F)[X][X]} {B C : ℝ} (hP : CoeffBound P B) (hQ : CoeffBound Q C) :
    CoeffBound (P + Q) (B + C) := fun e => by
  unfold coeffAt
  rw [Polynomial.coeff_add, Polynomial.coeff_add]
  exact (house_coe_add_le' _ _).trans (add_le_add (hP e) (hQ e))

theorem CoeffBound.neg {P : (𝓞 F)[X][X]} {B : ℝ} (hP : CoeffBound P B) : CoeffBound (-P) B := fun e => by
  unfold coeffAt
  rw [Polynomial.coeff_neg, Polynomial.coeff_neg, house_coe_neg']
  exact hP e

theorem CoeffBound.sub {P Q : (𝓞 F)[X][X]} {B C : ℝ} (hP : CoeffBound P B) (hQ : CoeffBound Q C) :
    CoeffBound (P - Q) (B + C) := by
  rw [sub_eq_add_neg]
  exact hP.add hQ.neg

private theorem sum_antidiagonal_ite_le (i A : ℕ) :
    ∑ x ∈ Finset.HasAntidiagonal.antidiagonal i, (if x.1 ≤ A then (1 : ℝ) else 0) ≤ A + 1 := by
  rw [Finset.sum_boole]
  have h : ((Finset.HasAntidiagonal.antidiagonal i).filter (fun x => x.1 ≤ A)).card ≤ (Finset.range (A + 1)).card := by
    refine Finset.card_le_card_of_injOn (fun x => x.1) ?_ ?_
    · intro x hx
      simp only [Finset.coe_filter, Set.mem_setOf_eq, Finset.mem_coe, Finset.mem_range] at hx ⊢
      omega
    · intro x hx y hy hxy
      simp only [Finset.coe_filter, Set.mem_setOf_eq, Finset.HasAntidiagonal.mem_antidiagonal] at hx hy
      exact Prod.ext hxy (by simp only at hxy; omega)
  rw [Finset.card_range] at h
  exact_mod_cast h

private theorem sum_antidiagonal_ite_nonneg (i A : ℕ) :
    0 ≤ ∑ x ∈ Finset.HasAntidiagonal.antidiagonal i, (if x.1 ≤ A then (1 : ℝ) else 0) :=
  Finset.sum_nonneg fun x _ => by split_ifs <;> norm_num

theorem CoeffBound.mul {P Q : (𝓞 F)[X][X]} {A T : ℕ} {B C : ℝ} (hbox : DegBox A T P) (hP : CoeffBound P B)
    (hQ : CoeffBound Q C) : CoeffBound (P * Q) ((A + 1) * (T + 1) * (B * C)) := by
  rintro ⟨i, j⟩
  have hB := hP.nonneg
  have hC := hQ.nonneg
  have hterm : ∀ x ∈ Finset.HasAntidiagonal.antidiagonal i, ∀ y ∈ Finset.HasAntidiagonal.antidiagonal j,
      house ((((P.coeff x.1).coeff y.1 * (Q.coeff x.2).coeff y.2 : 𝓞 F)) : F) ≤
        (if x.1 ≤ A then (1 : ℝ) else 0) * (if y.1 ≤ T then (1 : ℝ) else 0) * (B * C) := by
    intro x _ y _
    by_cases hx : x.1 ≤ A
    · by_cases hy : y.1 ≤ T
      · rw [if_pos hx, if_pos hy, one_mul, one_mul]
        exact (house_coe_mul_le' _ _).trans
          (mul_le_mul (hP (x.1, y.1)) (hQ (x.2, y.2)) (house_coe_nonneg' _) hB)
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (hbox.2 x.1) (not_le.1 hy)), zero_mul,
          house_coe_zero', if_neg hy]
        simp
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hbox.1 (not_le.1 hx)), Polynomial.coeff_zero,
        zero_mul, house_coe_zero', if_neg hx]
      simp
  unfold coeffAt
  simp only [Polynomial.coeff_mul, Polynomial.finsetSum_coeff]
  calc _ ≤ ∑ x ∈ Finset.HasAntidiagonal.antidiagonal i, ∑ y ∈ Finset.HasAntidiagonal.antidiagonal j,
        house ((((P.coeff x.1).coeff y.1 * (Q.coeff x.2).coeff y.2 : 𝓞 F)) : F) :=
        (house_coe_sum_le _ _).trans (Finset.sum_le_sum fun x _ => house_coe_sum_le _ _)
    _ ≤ ∑ x ∈ Finset.HasAntidiagonal.antidiagonal i, ∑ y ∈ Finset.HasAntidiagonal.antidiagonal j,
        (if x.1 ≤ A then (1 : ℝ) else 0) * (if y.1 ≤ T then (1 : ℝ) else 0) * (B * C) :=
        Finset.sum_le_sum fun x hx => Finset.sum_le_sum fun y hy => hterm x hx y hy
    _ = (∑ x ∈ Finset.HasAntidiagonal.antidiagonal i, (if x.1 ≤ A then (1 : ℝ) else 0)) *
        (∑ y ∈ Finset.HasAntidiagonal.antidiagonal j, (if y.1 ≤ T then (1 : ℝ) else 0)) * (B * C) := by
        rw [Finset.sum_mul_sum, Finset.sum_mul]
        exact Finset.sum_congr rfl fun x _ => by rw [Finset.sum_mul]
    _ ≤ _ := mul_le_mul (mul_le_mul (sum_antidiagonal_ite_le i A) (sum_antidiagonal_ite_le j T)
          (sum_antidiagonal_ite_nonneg j T) (by positivity)) le_rfl (mul_nonneg hB hC) (by positivity)

section Box
variable {R : Type} [CommRing R]

theorem DegBox.mono {A T A' T' : ℕ} {u : R[X][X]} (h : DegBox A T u) (hA : A ≤ A') (hT : T ≤ T') :
    DegBox A' T' u :=
  ⟨h.1.trans hA, fun i => (h.2 i).trans hT⟩

end Box

end AbcNumberFields.D
