import GaussianModel.SteinbergRankThree.GaussPoints.Multiplicity.Ideals.Defs
import GaussianModel.SteinbergRankThree.HodgeIndex.VarietyTheory

noncomputable section
namespace SteinbergRankThree.Gauss
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Hodge Hodge.Variety
open scoped NNReal

variable {F : Lin} [Tensor F] {k : SubField F} {a b : Letters F} {X Y : Sys F} {s s' : ℝ} {t : ℝ≥0}

namespace Letters

@[simp] theorem power_single : power k (.single X t) s = asSystem k X ^ ⌊s * t⌋₊ := Finsupp.prod_single_index (by simp)

theorem power_eq {u : Finset (Sys F)} (l : a.support ⊆ u) : a.power k s = ∏ X ∈ u, asSystem k X ^ ⌊s * a X⌋₊ :=
  Finsupp.prod_of_support_subset _ l _ (by simp)

theorem power_of_nonpos (h : s ≤ 0) : a.power k s = 1 :=
  Finset.prod_eq_one fun X _ => by simp [Nat.floor_of_nonpos (mul_nonpos_of_nonpos_of_nonneg h (a X).coe_nonneg)]

theorem power_mul_dvd : a.power k s * b.power k s ∣ power k (a + b) s := by
  obtain h | h := le_total s 0
  · simp [power_of_nonpos h]
  rw [power_eq (Finsupp.support_mono (le_self_add : a ≤ a + b)), power_eq (Finsupp.support_mono (le_add_self : b ≤ a + b)), ← Finset.prod_mul_distrib]
  refine Finset.prod_dvd_prod_of_dvd _ _ fun X _ => pow_add (asSystem k X) .. ▸ pow_dvd_pow _ (Nat.le_floor ?_)
  simpa [mul_add] using add_le_add (Nat.floor_le (a := s * a X) (by positivity)) (Nat.floor_le (a := s * b X) (by positivity))

theorem power_dvd (l : a ≤ b) : a.power k s ∣ b.power k s := add_tsub_cancel_of_le l ▸ (Dvd.intro _ rfl).trans power_mul_dvd

variable [Complete F] {V : Hodge.Variety F} (f : a.Finite V)
include f

end Letters
end SteinbergRankThree.Gauss
