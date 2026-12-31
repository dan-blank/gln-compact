import ArtinConjecture.GaloisFields.Families.ComplexIndependence.LimitOverOpenIdeals
set_option autoImplicit false
set_option maxHeartbeats 800000
open CategoryTheory ArtinGalois.Fam Matrix
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.CochainHomotopyLifting
variable {B : Base} {D : Datum B} {c : Coef B}

theorem galK_inv {γ : DworkFamily.St.AbsGaloisRat} (h : GalK D γ) : GalK D γ⁻¹ := by
  refine ⟨inv_mem h.1, fun x hx => ?_⟩
  have : NumberField D.K := D.nK
  let f : D.K →ₗ[ℚ] D.K := (gRes D γ h).toRatAlgHom.toLinearMap
  obtain ⟨y, hy⟩ := LinearMap.surjective_of_injective (f := f) (gRes D γ h).injective ⟨x, hx⟩
  have e : γ (y : DworkFamily.St.Qb) = x := congrArg Subtype.val hy
  rw [← e]
  convert y.2 using 1
  exact γ.symm_apply_apply _

variable {n : ℕ} {W0 : BasicWeightData D}

variable {L : Type} [Field L] (y : bT D c →+* L)

theorem at_ext {f g : bT D c} (h : ∀ n, f.at n = g.at n) : f = g := funext h
theorem ind_at (A : Set ℕ) (n : ℕ) : (ind (D := D) (c := c) A).at n = if n ∈ A then 1 else 0 := rfl
theorem at_mul (f g : bT D c) (n : ℕ) : (f * g).at n = f.at n * g.at n := rfl
theorem at_add (f g : bT D c) (n : ℕ) : (f + g).at n = f.at n + g.at n := rfl
theorem at_one (n : ℕ) : (1 : bT D c).at n = 1 := rfl
theorem at_zero (n : ℕ) : (0 : bT D c).at n = 0 := rfl

theorem at_sum {ι : Type} (t : Finset ι) (f : ι → bT D c) (n : ℕ) : (∑ i ∈ t, f i).at n = ∑ i ∈ t, (f i).at n := by
  induction t using Finset.induction_on with
  | empty => rfl
  | insert a t h ih => rw [Finset.sum_insert h, Finset.sum_insert h, at_add, ih]

theorem y_congr {A : Set ℕ} (hA : y (ind A) = 1) {f g : bT D c} (h : ∀ n ∈ A, f.at n = g.at n) : y f = y g := by
  have e : f * ind A = g * ind A := at_ext fun n => by
    rw [at_mul, at_mul, ind_at]
    by_cases hn : n ∈ A
    · rw [h n hn]
    · simp [hn]
  simpa [hA] using congrArg y e

theorem ind_inter {A A' : Set ℕ} (h : y (ind A) = 1) (h' : y (ind A') = 1) : y (ind (A ∩ A')) = 1 := by
  rw [show ind (D := D) (c := c) (A ∩ A') = ind A * ind A' from at_ext fun n => by
    rw [at_mul, ind_at, ind_at, ind_at]
    by_cases hn : n ∈ A <;> by_cases hn' : n ∈ A' <;> simp [hn, hn'], map_mul, h, h', mul_one]

theorem rankAtPoint_spec (rk : ℕ → ℕ) {R : ℕ} (hR : ∀ n, rk n ≤ R) : y (ind {n | rk n = rankAtPoint y rk}) = 1 := by
  have h : ∃ r, y (ind {n | rk n = r}) = 1 := by
    by_contra h
    push Not at h
    have z : ∀ k, y (ind {n | rk n < k}) = 0 := by
      intro k
      induction k with
      | zero =>
        rw [show ind (D := D) (c := c) {n | rk n < 0} = 0 from at_ext fun n => by simp [ind_at, at_zero], map_zero]
      | succ k ih =>
        rw [show ind (D := D) (c := c) {n | rk n < k + 1} = ind {n | rk n < k} + ind {n | rk n = k} from
          at_ext fun n => by
            rw [at_add, ind_at, ind_at, ind_at]
            simp only [Set.mem_ofPred_eq]
            rcases lt_trichotomy (rk n) k with h1 | h1 | h1
            · rw [if_pos (by omega), if_pos h1, if_neg (by omega), add_zero]
            · rw [if_pos (by omega), if_neg (by omega), if_pos h1, zero_add]
            · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), add_zero],
          map_add, ih, zero_add]
        have idm : IsIdempotentElem (ind (D := D) (c := c) {n | rk n = k}) := at_ext fun n => by
          rw [at_mul, ind_at]
          by_cases hn : n ∈ {n | rk n = k} <;> simp [hn]
        rcases IsIdempotentElem.iff_eq_zero_or_one.1 (idm.map y) with h0 | h0
        · exact h0
        · exact absurd h0 (h k)
    have := z (R + 1)
    rw [show ind (D := D) (c := c) {n | rk n < R + 1} = 1 from at_ext fun n => by
      rw [ind_at, at_one]; exact if_pos (show rk n < R + 1 by have := hR n; omega), map_one] at this
    exact one_ne_zero this
  simp only [rankAtPoint, dif_pos h]
  exact Nat.find_spec h

abbrev entry {rk rk' : ℕ → ℕ} (M : ∀ n, Matrix (Fin (rk' n)) (Fin (rk n)) (LevelWeightDiamondAlgebra D c n)) (a b : ℕ) : bT D c :=
  show ∀ n, AbstractLevelHeckeAlgebra D c n from fun n =>
    if h : a < rk' n ∧ b < rk n then algebraMap (LevelWeightDiamondAlgebra D c n) (AbstractLevelHeckeAlgebra D c n) (M n ⟨a, h.1⟩ ⟨b, h.2⟩) else 0

theorem entry_at {rk rk' : ℕ → ℕ} (M : ∀ n, Matrix (Fin (rk' n)) (Fin (rk n)) (LevelWeightDiamondAlgebra D c n)) (a b n : ℕ)
    (ha : a < rk' n) (hb : b < rk n) :
    (entry M a b).at n = algebraMap (LevelWeightDiamondAlgebra D c n) (AbstractLevelHeckeAlgebra D c n) (M n ⟨a, ha⟩ ⟨b, hb⟩) := dif_pos ⟨ha, hb⟩

theorem matrixAtPoint_apply₃ {rk rk' : ℕ → ℕ} (M : ∀ n, Matrix (Fin (rk' n)) (Fin (rk n)) (LevelWeightDiamondAlgebra D c n))
    (a : Fin (rankAtPoint y rk')) (b : Fin (rankAtPoint y rk)) : matrixFamilyAtPoint y M a b = y (entry M a b) := rfl

def Bd (rk : ℕ → ℕ) : Prop := y (ind {n | rk n = rankAtPoint y rk}) = 1

variable {rk rk' rk'' : ℕ → ℕ}

theorem matrixAtPoint_one₂ (hr : Bd y rk) : (matrixFamilyAtPoint y fun n => (1 : Matrix (Fin (rk n)) (Fin (rk n)) (LevelWeightDiamondAlgebra D c n))) = 1 := by
  ext a b
  rw [matrixAtPoint_apply₃]
  have key : y (entry (fun n => (1 : Matrix (Fin (rk n)) (Fin (rk n)) (LevelWeightDiamondAlgebra D c n))) a b) = y (if a = b then 1 else 0) := by
    refine y_congr y hr fun n hn => ?_
    rw [entry_at _ _ _ n (lt_of_lt_of_eq a.2 hn.symm) (lt_of_lt_of_eq b.2 hn.symm)]
    by_cases h : a = b
    · rw [if_pos h, at_one]; subst h; simp
    · rw [if_neg h, at_zero]
      have hne : (⟨a.val, lt_of_lt_of_eq a.2 hn.symm⟩ : Fin (rk n)) ≠ ⟨b.val, lt_of_lt_of_eq b.2 hn.symm⟩ :=
        fun e => h (Fin.ext (congrArg (fun z => Fin.val z) e :))
      exact (congrArg (algebraMap (LevelWeightDiamondAlgebra D c n) (AbstractLevelHeckeAlgebra D c n)) (Matrix.one_apply_ne hne)).trans
        (map_zero (algebraMap (LevelWeightDiamondAlgebra D c n) (AbstractLevelHeckeAlgebra D c n)))
  rw [key, Matrix.one_apply]
  split_ifs <;> simp

theorem matrixAtPoint_mul (hr : Bd y rk) (hr' : Bd y rk') (hr'' : Bd y rk'')
    (M : ∀ n, Matrix (Fin (rk'' n)) (Fin (rk' n)) (LevelWeightDiamondAlgebra D c n)) (N : ∀ n, Matrix (Fin (rk' n)) (Fin (rk n)) (LevelWeightDiamondAlgebra D c n)) :
    (matrixFamilyAtPoint y fun n => M n * N n) = matrixFamilyAtPoint y M * matrixFamilyAtPoint y N := by
  ext a b
  simp only [Matrix.mul_apply, matrixAtPoint_apply₃, ← map_mul, ← map_sum]
  refine y_congr y (ind_inter y hr'' (ind_inter y hr' hr)) fun n hn => ?_
  obtain ⟨h2, h1, h0⟩ := hn
  have ha : a.val < rk'' n := lt_of_lt_of_eq a.2 h2.symm
  have hb : b.val < rk n := lt_of_lt_of_eq b.2 h0.symm
  rw [entry_at _ _ _ n ha hb, Matrix.mul_apply, map_sum]
  rw [at_sum]
  refine Fintype.sum_equiv (finCongr h1) _ _ fun k => ?_
  rw [map_mul, at_mul]
  exact (congrArg₂ (· * ·) (entry_at M a k.val n ha k.2) (entry_at N k.val b n k.2 hb)).symm

end ArtinGaloisProofs.CochainHomotopyLifting
