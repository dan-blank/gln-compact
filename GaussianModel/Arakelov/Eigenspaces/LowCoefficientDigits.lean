import GaussianModel.Arakelov.Transfer.CellValues

noncomputable section
namespace Arakelov.Eigen
open Filter Topology GaussianVarieties GaussianFoundations Arakelov.Transfer
open RankTwoForms.Planes (Adm)
open scoped ENNReal
variable {A B σ I I' : Type} [CommRing A] [CommRing B] [Fintype σ] [DecidableEq σ] {n w : I → ℕ} {x y : I → A}

def Slow (n w : I → ℕ) (x : I → A) : Prop := ∃ S : Set A, S.Finite ∧ ∀ k > 0, ∃ c, HasFewDigits n c ∧ ∀ i, HasGeneratedWeightLeCost S (x i) (c i * 2 ^ (w i / k))

namespace Slow
theorem map (h : Slow n w x) (φ : A →+* B) : Slow n w (φ <| x ·) :=
  h.elim fun _ ⟨f, h⟩ => ⟨_, f.image φ, fun k p => (h k p).imp fun _ h => ⟨h.1, fun i => (h.2 i).image φ fun _ => Set.mem_image_of_mem _⟩⟩

theorem comp (h : Slow n w x) (e : I' → I) {n' w' : I' → ℕ} (s : Arakelov.Short n' (n <| e ·)) (l : ∀ i, w (e i) ≤ w' i) : Slow n' w' (x <| e ·) :=
  h.imp fun _ => .imp_right fun h k p => (h k p).elim fun _ h => ⟨_, (h.1.comp e).unit s, fun i => (h.2 _).le (by grw [l i])⟩

theorem mul (h : Slow n w x) (d : Digits n y) : Slow n w fun i => x i * y i := by
  obtain ⟨⟨S, f, h⟩, T, c, g, few, d⟩ := And.intro h d.cost
  exact ⟨_, f.union g, fun k p => (h k p).elim fun _ h => ⟨_, h.1.mul few, fun i => (((h.2 i).mono (by simp)).mul ((d i).mono (by simp))).le (mul_right_comm ..).le⟩⟩

theorem sum {x : I → ℕ → A} (h : Slow (I := Σ i, Fin (n i)) (n ·.1) (w ·.1) fun p => x p.1 p.2) : Slow n w fun i => ∑ e : Fin (n i), x i e :=
  h.imp fun _ => .imp_right fun h k p => by
    obtain ⟨c, ⟨C, few⟩, h⟩ := h k p
    exact ⟨_, Short.refl.hasFewDigits_of_short.mul (⟨C, fun _ => le_rfl⟩ : HasFewDigits n _), fun i => (HasGeneratedWeightLeCost.sum fun e _ => (h ⟨i, e⟩).le (Nat.mul_le_mul_right _ (few _))).le (by simp [mul_assoc])⟩
end Slow

theorem small_majorant {S : Set A} {C b : ℕ} {f : MvPowerSeries σ A} (h : Majorant S (C : ℝ≥0∞)⁻¹ f b) (z : f.constantCoeff = 0) (p : 0 < b) : Majorant S ((b * C : ℕ) : ℝ≥0∞)⁻¹ f 1 := by
  obtain ⟨c, h, l⟩ := h
  refine ⟨fun m => if m = 0 then 0 else c m, fun m => by by_cases e : m = 0 <;> simp [e, z, HasGeneratedWeightLeCost.zero, h], le_trans ?_ (ENNReal.inv_mul_le_one b)⟩
  refine le_trans ?_ (mul_le_mul_right l _)
  rw [← ENNReal.tsum_mul_left, Nat.cast_mul, ENNReal.mul_inv (by simp) (by simp)]
  refine ENNReal.tsum_le_tsum fun m => ?_
  by_cases e : m = 0 <;> simp only [e, ite_true, ite_false, Nat.cast_zero, zero_mul, zero_le]
  grw [mul_pow, pow_le_of_le_one zero_le (by simpa) (by simpa [Finsupp.degree_eq_zero_iff]), mul_left_comm]

theorem slow_coeff {f g : MvPowerSeries σ A} (hf : IsTame f) (hg : IsTame g) (one : g.constantCoeff = 1) :
    Slow (I := (σ →₀ ℕ) × ℕ) (·.1.degree) (·.2) fun p => (f * g ^ p.2).coeff p.1 := by
  classical
  obtain ⟨⟨a, hf⟩, b, hg⟩ := And.intro hf hg
  obtain ⟨⟨S, C⟩, h⟩ := eventually_atTop.1 (hf.and hg)
  obtain ⟨hf, hg⟩ := h (S, C + 1) (by simp)
  refine ⟨S, S.finite_toSet, fun k p => ⟨_, (HasFewDigits.const (a * 2)).mul (Short.refl.pow (((b + 1) ^ k + 1) * (C + 1))), fun m =>
    (Majorant.cost (n := a * 2 * 2 ^ (m.2 / k)) (C := ((b + 1) ^ k + 1) * (C + 1)) ?_ (by positivity) _).le (mul_right_comm ..).le⟩⟩
  have two {j} (l : j ≤ k) := (small_majorant (b := (b + 1) ^ k + 1) (((hg.pow j).add Majorant.one.neg).le (by norm_cast; gcongr <;> simp)) (by simp [one]) (by simp)).add .one
  simp only [neg_add_cancel_right, one_add_one_eq_two] at two
  have := ((hf.mono le_rfl (ENNReal.inv_le_inv.2 (Nat.cast_le.2 (Nat.le_mul_of_pos_left _ (by simp)))) le_rfl).mul (two (Nat.mod_lt m.2 p).le)).mul ((two le_rfl).pow (m.2 / k))
  rw [mul_assoc f, ← pow_mul, ← pow_add, Nat.mod_add_div] at this; exact mod_cast this

open Polynomial

open Setting Ground
variable [Ground]

end Arakelov.Eigen
