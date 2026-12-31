import GaussianModel.SteinbergRankThree.Separation.WeilNumbers.Defs
import GaussianModel.SteinbergRankThree.ArithmeticGroup.LocalPlaces

noncomputable section
namespace SteinbergRankThree.Gauss.Parabolic
open Filter Topology Matrix
open scoped MatrixGroups

variable {p : ℕ} [Fact p.Prime]

theorem prime_ne : (p : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero

def wt (i k : Fin 3) : ℤ := (if i = 0 then 1 else 0) - if k = 0 then 1 else 0

theorem conj_slope (m : SL(3, ℚ_[p])) (i k) :
    (Separation.slope p * m * (Separation.slope p)⁻¹) i k = ((p : ℚ_[p]) ^ 3) ^ wt i k * m i k := by
  have n := prime_ne (p := p)
  have e := congrArg (fun g : SL(3, ℚ_[p]) => g.1 i k) (inv_mul_cancel_right (Separation.slope p * m) (Separation.slope p))
  generalize Separation.slope p * m * (Separation.slope p)⁻¹ = g at e
  simp only [Matrix.SpecialLinearGroup.coe_mul] at e
  simp only [Separation.slope, mul_diagonal, diagonal_mul] at e
  fin_cases i <;> fin_cases k <;> simp [wt, -mul_eq_mul_left_iff] at e ⊢ <;> field_simp at e <;> (try field_simp) <;> linear_combination e

theorem conj_slope_zpow (j : ℤ) (m : SL(3, ℚ_[p])) (i k) :
    (Separation.slope p ^ j * m * (Separation.slope p ^ j)⁻¹) i k = ((p : ℚ_[p]) ^ 3) ^ (j * wt i k) * m i k := by
  have n := pow_ne_zero 3 (prime_ne (p := p))
  have step (j : ℤ) : Separation.slope p ^ (j + 1) * m * (Separation.slope p ^ (j + 1))⁻¹ =
    Separation.slope p * (Separation.slope p ^ j * m * (Separation.slope p ^ j)⁻¹) * (Separation.slope p)⁻¹ := by group
  induction j with
  | zero => simp
  | succ j h => rw [step, conj_slope, h, ← mul_assoc, ← zpow_add₀ n]; ring_nf
  | pred j h =>
    apply mul_left_cancel₀ (zpow_ne_zero (wt i k) n)
    rw [← conj_slope, ← step, sub_add_cancel, h, ← mul_assoc, ← zpow_add₀ n]; ring_nf

variable [Datum] (s : Split ℚ_[p])

def slopeAt : G := s.sl (Separation.slope p)

def levi : Subgroup G := Subgroup.centralizer {slopeAt s}

def unip (x y : ℚ_[p]) : G := s.sl ⟨!![1, 0, 0; x, 1, 0; y, 0, 1], by simp [det_fin_three]⟩

variable {s} {g m : G} {x y x' y' : ℚ_[p]} {α : Type*} {l : Filter α}

theorem mem_levi_iff_commute : g ∈ levi s ↔ Commute g (slopeAt s) := Subgroup.mem_centralizer_singleton_iff

theorem sl_conj (c) (g : G) : s.sl c * g * (s.sl c)⁻¹ = s.sl (c * s.slAt g * c⁻¹ * (s.slAt g)⁻¹) * g := by
  rw [show c * s.slAt g * c⁻¹ * (s.slAt g)⁻¹ = c * (s.slAt g * c⁻¹ * (s.slAt g)⁻¹) by group, map_mul, ← s.conj_sl, map_inv]; group

theorem entry_conj (j : ℤ) (g : G) (i k) :
    s.slAt (slopeAt s ^ j * g * (slopeAt s ^ j)⁻¹) i k = ((p : ℚ_[p]) ^ 3) ^ (j * wt i k) * s.slAt g i k := by
  rw [← conj_slope_zpow]; simp only [slopeAt, map_mul, map_inv, map_zpow, s.slAt_sl]

theorem mem_levi : g ∈ levi s ↔ ∀ i k, wt i k ≠ 0 → s.slAt g i k = 0 := by
  rw [mem_levi_iff_commute]
  refine ⟨fun h i k n => ?_, fun h => ?_⟩
  · have e := entry_conj (s := s) 1 g i k
    rw [zpow_one, h.symm.mul_inv_cancel, one_mul] at e
    by_contra z
    have := congrArg Padic.valuation (mul_right_cancel₀ z ((one_mul _).trans e))
    simp [n] at this
  · have e : Separation.slope p * s.slAt g * (Separation.slope p)⁻¹ = s.slAt g := by
      ext i k; rw [conj_slope]
      by_cases z : wt i k = 0
      · rw [z, zpow_zero, one_mul]
      · rw [h i k z, mul_zero]
    exact (mul_inv_eq_iff_eq_mul.1 (by rw [slopeAt, sl_conj, e]; simp)).symm

theorem mem_levi_iff : g ∈ levi s ↔ s.slAt g 0 1 = 0 ∧ s.slAt g 0 2 = 0 ∧ s.slAt g 1 0 = 0 ∧ s.slAt g 2 0 = 0 := by
  simp [mem_levi, Fin.forall_fin_succ, wt, and_assoc]

theorem mem_levi_iff_single : g ∈ levi s ↔ Commute (s.mat g.1.1) (single 0 0 1) := by
  simp [mem_levi_iff, commute_iff_eq, ← Matrix.ext_iff, Fin.forall_fin_succ, eq_comm (a := (0 : ℚ_[p])), and_assoc]

@[fun_prop] theorem continuous_entry (i k) : Continuous fun g : G => s.slAt g i k := (continuous_subtype_val.comp s.continuous_slAt).matrix_elem i k

theorem unip_eq {c : SL(3, ℚ_[p])} (h : c.1 = !![1, 0, 0; x, 1, 0; y, 0, 1]) : s.sl c = unip s x y := congrArg s.sl (Subtype.ext h)

@[simp] theorem unip_zero : unip s 0 0 = 1 := (unip_eq (c := 1) one_fin_three).symm.trans (map_one _)

@[fun_prop] theorem continuous_unip [TopologicalSpace α] {x y : α → ℚ_[p]} (a : Continuous x) (b : Continuous y) :
    Continuous fun t => unip s (x t) (y t) :=
  s.continuous_sl.comp (.subtype_mk (continuous_matrix fun i k => by fin_cases i <;> fin_cases k <;> simp <;> fun_prop) _)

attribute [irreducible] slopeAt unip

end SteinbergRankThree.Gauss.Parabolic
