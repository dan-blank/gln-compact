import GaussianModel.SteinbergRankThree.Separation.SpecialFibre.Basic.RealFiniteParts
import Mathlib.NumberTheory.NumberField.CanonicalEmbedding.NormLeOne
import Mathlib.NumberTheory.NumberField.ClassNumber
import Mathlib.NumberTheory.NumberField.ProductFormula

noncomputable section
namespace SteinbergRankThree.Separation
open GaussianFoundations NumberField Filter Topology

variable [Datum] {N : ℕ} {i j k : ℤ} {u : Addr} {v : RealAddress}

def dil : Gt := toGt (Units.map (algebraMap E D).toMonoidHom beta)

theorem val_dil_zpow (k : ℤ) : (dil ^ k).1.1 = addr (algebraMap E D (beta.1 ^ k)) := by
  rw [dil, ← map_zpow, ← map_zpow, ← Units.val_zpow_eq_zpow_val]; rfl
theorem dil_mul_comm (k : ℤ) (u : Addr) : (dil ^ k).1.1 * u = u * (dil ^ k).1.1 := by rw [val_dil_zpow, Alg.of_algebraMap, Algebra.commutes]
theorem commute_dil (g : Gt) : Commute dil g := Subtype.ext (Units.ext (by simpa using dil_mul_comm 1 g.1.1))
@[simp] theorem dil_smul (y : CMPoint) : dil • y = y := by
  obtain ⟨g, x, rfl⟩ := y.exists_eq
  rw [smul_smul, commute_dil, mul_smul, Special.smul_point_eq_iff (g := dil) |>.2 ⟨Units.map (algebraMap E D).toMonoidHom beta, x.pt.field.algebraMap_mem beta.1, rfl⟩]
@[simp] theorem dil_zpow_smul (k : ℤ) (y : CMPoint) : dil ^ k • y = y := (MulAction.stabilizer Gt y).zpow_mem (dil_smul y) k
@[simp] theorem dil_zpow_inv_smul (k : ℤ) (y : CMPoint) : (dil ^ k)⁻¹ • y = y := by rw [← zpow_neg, dil_zpow_smul]
def dilRe (k : ℤ) : RealAddress →L[ℝ] RealAddress := reRight (dil ^ k).1.1

theorem re_dilRe (k v) : re (dilRe k v) = re v * (dil ^ k).1.1 := re_reRight ..
@[simp] theorem dilRe_zero (v) : dilRe 0 v = v := by simp [dilRe]
@[simp] theorem dilRe_dilRe (i j v) : dilRe i (dilRe j v) = dilRe (i + j) v := by simp [dilRe, add_comm i, zpow_add]
theorem mem_shell : v ∈ shell ↔ ‖v‖ ≤ 1 ∧ 1 ≤ ‖dilRe (-1) v‖ := by
  rw [← size_re (dilRe _ _), re_dilRe, ← dil_mul_comm, val_dil_zpow, zpow_neg_one, ← Units.val_inv_eq_inv_val]; rfl
@[simp] theorem neg_mem_shell : -v ∈ shell ↔ v ∈ shell := by simp [mem_shell]
end SteinbergRankThree.Separation
