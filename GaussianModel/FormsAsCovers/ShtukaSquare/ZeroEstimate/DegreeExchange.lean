import GaussianModel.QuaternionForms.Length.Matrix.Theorems

noncomputable section
namespace FormsAsCovers.Blur.Zero
open Finset QuaternionForms Matrix GaussianFoundations.Laurent
open scoped Kronecker ENNReal

variable {A A' E I J H : Type} [Ring A] [Ring A'] [VField E] {t : ℕ}

def kron (x : Fin t → Matrix I J A) : Matrix (Fin t → I) (Fin t → J) A := .of fun a b => (List.ofFn fun i => x i (a i) (b i)).prod

theorem kron_succ (x : Fin (t + 1) → Matrix I J A) :
    kron x = (x 0 ⊗ₖ kron (x ·.succ)).submatrix (Fin.consEquiv fun _ => I).symm (Fin.consEquiv fun _ => J).symm := by
  ext a b; simp [kron, Fin.tail]

theorem kron_add (x y : Fin t → Matrix I J A) : kron (x + y) = ∑ S : Finset (Fin t), kron (S.piecewise x y) := by
  ext a b
  rw [Matrix.sum_apply]
  refine ((MultilinearMap.mkPiAlgebraFin ℤ t A).map_add_univ (fun i => x i (a i) (b i)) fun i => y i (a i) (b i)).trans (sum_congr rfl fun S _ => ?_)
  exact congrArg (fun f => (List.ofFn f).prod) (funext fun i => by by_cases m : i ∈ S <;> simp [m])

def low (n : ℝ) (X Y : Fin t → Matrix I J A) : Matrix (Fin t → I) (Fin t → J) A := ∑ S : Finset (Fin t) with #S ≤ n, kron (S.piecewise (X - Y) Y)

variable [Fintype I] [Fintype J] [Fintype H] {θ ε : ℝ} {β : Type*} [MulAction 𝔖 β] [Nominal β] {z : β}

theorem matrix_apart {x : Matrix I J E} : x ⫫ z ↔ ∀ a b, x a b ⫫ z := (pi_apart (x := (x : I → J → E))).trans (forall_congr' fun _ => pi_apart)

theorem kron_apart {x : Fin t → Matrix I J E} (h : ∀ i, x i ⫫ z) : kron x ⫫ z :=
  matrix_apart.2 fun _ _ => List.prod_induction (· ⫫ z) (fun _ _ => Apart.mul) Apart.one (List.forall_mem_ofFn_iff.2 fun i => matrix_apart.1 (h i) ..)

theorem kron_mul {x : Fin t → Matrix H I E} {y : Fin t → Matrix I J E} (h : Pairwise fun i j => x i ⫫ y j) : kron x * kron y = kron fun i => x i * y i := by
  induction t with
  | zero => ext; simp [kron, Matrix.mul_apply]
  | succ t ih =>
    simp only [kron_succ (t := t), submatrix_mul_equiv, ← ih (x := (x ·.succ)) (y := (y ·.succ)) fun i j n => h (by simpa)]
    congr 1
    ext a b
    simp only [Matrix.mul_apply, kroneckerMap_apply, Fintype.sum_prod_type, sum_mul_sum]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => Commute.mul_mul_mul_comm
      (matrix_apart.1 (matrix_apart.1 (kron_apart fun i => h (Fin.succ_ne_zero i)).symm ..).symm ..).commute ..

omit [Fintype I] [Fintype J] in
theorem kron_int {x : Fin t → Matrix I J E} (h : ∀ i, 0 ≤ Mx.v (x i)) : 0 ≤ Mx.v (kron x) :=
  Mx.le_v.2 fun _ _ => (integers E).list_prod_mem (List.forall_mem_ofFn_iff.2 fun i => Mx.le_v.1 (h i) ..)

theorem rks_tensor_le {a b : E} (h : a ⫫ b) (int : 0 ≤ v a) (θ r : ℝ) : rks r (a * b) ≤ rks θ a * rks r b + rks (r - θ) b := by
  obtain ⟨c, s, k⟩ := exists_splits_apart θ h
  rw [show a * b = a * c * b * a + (a - a * c * a) * b by rw [mul_assoc _ b, ← h.commute.eq]; noncomm_ring, ← s.rank_left,
    ← rks_idem_mul (h.mul k) s.idem_left s.left]
  exact (rks_add_le ..).trans (add_le_add (rks_mul_int_le int ..) (rks_mul_le_of_left s.rest ..))

theorem rks_kron_le {x : Fin t → Matrix Unit J E} (h : Pairwise fun i j => x i ⫫ x j) (int : ∀ i, 0 ≤ Mx.v (x i)) (θ0 : 0 < θ) (ε0 : 0 < ε) (ε1 : ε ≤ 1)
    (r : ℝ) : Mx.rks r (kron x) ≤ (∏ i, (Mx.rks θ (x i) + ε)) * ε ^ (-(r / θ)) := by
  induction t generalizing r with
  | zero =>
    rw [Fin.prod_univ_zero, one_mul]
    obtain l | l := lt_or_ge r 0
    · rw [Mx.rks_eq_zero ((EReal.coe_lt_coe l).trans_le (kron_int int))]; positivity
    · exact (Mx.rks_le_rows ..).trans (by simpa using Real.one_le_rpow_of_pos_of_le_one_of_nonpos ε0 ε1 (neg_nonpos.2 (div_nonneg l θ0.le)))
  | succ t ih =>
    have p := (kron_apart fun i => h (Fin.succ_ne_zero i)).symm
    obtain ⟨a, b, q, la, lb, va, -⟩ := Mx.exists_like_pair p
    have ih := ih (x := (x ·.succ)) (fun i j n => h (by simpa)) fun _ => int _
    rw [kron_succ, Mx.rks_submatrix, (la.kronecker lb p q).rks, Fin.prod_univ_succ, la.rks]
    simp only [lb.rks, Fintype.card_prod, Fintype.card_unique, Nat.cast_one, one_mul] at ih ⊢
    refine (rks_tensor_le q (va ▸ int 0) θ r).trans ((add_le_add (mul_le_mul_of_nonneg_left (ih r) (rks_nonneg ..)) (ih _)).trans_eq ?_)
    rw [show -((r - θ) / θ) = -(r / θ) + 1 by field_simp; ring, Real.rpow_add_one ε0.ne']
    ring

variable {N : Fin t → Matrix Unit I E} {X Y : Fin t → Matrix I J E} (apart : Pairwise fun i j => (N i, X i, Y i) ⫫ (N j, X j, Y j))
  (near : ∀ i, Mx.rks θ (N i * (X i - Y i)) ≤ ε) (θ0 : 0 < θ) (ε0 : 0 < ε) (ε1 : ε ≤ 1)
include apart near θ0 ε0 ε1

theorem trade (x : ∀ i, 0 ≤ Mx.v (N i * X i)) (y : ∀ i, 0 ≤ Mx.v (N i * Y i)) (n r : ℝ) :
    Mx.rks r (kron N * (kron X - low n X Y)) ≤ 4 ^ t * ε ^ (n - r / θ) := by
  have : kron X - low n X Y = ∑ S : Finset (Fin t) with ¬#S ≤ n, kron (S.piecewise (X - Y) Y) := by
    rw [sub_eq_iff_eq_add', low, sum_filter_add_sum_filter_not, ← kron_add, sub_add_cancel]
  rw [this, Matrix.mul_sum]
  refine (Mx.rks_sum_le ..).trans ((sum_le_card_nsmul _ _ (2 ^ t * ε ^ n * ε ^ (-(r / θ))) fun S m => ?_).trans ?_)
  · have fix (i) (g : 𝔖) (e : g • (N i, X i, Y i) = (N i, X i, Y i)) :
        g • N i = N i ∧ g • S.piecewise (X - Y) Y i = S.piecewise (X - Y) Y i ∧ g • (N i * S.piecewise (X - Y) Y i) = N i * S.piecewise (X - Y) Y i := by
      simp only [Prod.smul_mk, Prod.mk.injEq] at e
      have k : g • S.piecewise (X - Y) Y i = S.piecewise (X - Y) Y i := by by_cases m : i ∈ S <;> simp [m, smul_sub, e]
      refine ⟨e.1, k, ?_⟩
      conv_rhs => rw [← e.1, ← k]
      ext; simp [Matrix.mul_apply, smul_sum]
    rw [kron_mul fun i j n => (((apart n).of fun g e => (fix i g e).1).symm.of fun g e => (fix j g e).2.1).symm]
    refine (rks_kron_le (fun i j n => (((apart n).of fun g e => (fix i g e).2.2).symm.of fun g e => (fix j g e).2.2).symm) (fun i => ?_) θ0 ε0 ε1 r).trans
      (mul_le_mul_of_nonneg_right ?_ (by positivity))
    · by_cases m : i ∈ S
      · simpa only [piecewise_eq_of_mem _ _ _ m, Pi.sub_apply, Matrix.mul_sub] using Mx.le_v_sub (x i) (y i)
      · simpa only [piecewise_eq_of_notMem _ _ _ m] using y i
    calc _ ≤ ∏ i, 2 * if i ∈ S then ε else 1 := by
          gcongr with i
          · exact fun _ _ => add_nonneg (Mx.rks_nonneg ..) ε0.le
          split_ifs with m
          · simpa [m, two_mul] using near i
          · exact (add_le_add (Mx.rks_le_rows ..) ε1).trans (by norm_num)
      _ ≤ _ := by
          rw [prod_mul_distrib]
          simpa using Real.rpow_le_rpow_of_exponent_ge ε0 ε1 (not_le.1 (mem_filter.1 m).2).le
  · rw [nsmul_eq_mul]
    refine (mul_le_mul_of_nonneg_right (Nat.cast_le.2 (card_le_univ _)) (by positivity)).trans_eq ?_
    rw [sub_eq_add_neg, Real.rpow_add ε0, show (4 : ℝ) = 2 * 2 by norm_num, mul_pow]
    simp [mul_assoc]

end FormsAsCovers.Blur.Zero
