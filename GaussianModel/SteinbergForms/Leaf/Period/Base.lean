import GaussianModel.SteinbergForms.Leaf.Defs
import GaussianModel.SteinbergForms.Leaf.FarguesFontaineCurve.FundamentalExactSequence
import GaussianModel.SteinbergForms.Leaf.FarguesFontaineCurve.AnalyticFamilies

noncomputable section
namespace SteinbergForms.Leaf
open SteinbergRankThree.Datum (ℓ)
open Roots (log unity fn)
open Matrix Finset
open scoped MatrixGroups NNReal

section
variable {R ι : Type*} [CommRing R] [Fintype ι] [DecidableEq ι] (v : Valuation R ℝ≥0)
theorem pow_dvd_mul_det {M : Matrix ι ι R} {t a : R} {c : ι → R} {k} (h : ∀ i j, t ∣ a * M i j - c i * M k j) :
    t ^ (Fintype.card ι - 1) ∣ a ^ (Fintype.card ι - 1) * M.det := by
  choose N e using h
  have p (a : R) : a ^ (Fintype.card ι - 1) = ∏ i, if i = k then 1 else a := by simp [prod_ite, filter_ne']
  refine ⟨det (of fun i j => if i = k then M k j else N i j), ?_⟩
  rw [p, p, ← det_mul_column, ← det_mul_column]
  refine det_eq_of_forall_row_eq_smul_add_const (fun i => if i = k then 0 else c i) k (by simp) fun i j => ?_
  by_cases h : i = k <;> simp [h, ← e]
end

variable [SteinbergRankThree.Datum] {K : Type} [NontriviallyNormedField K] [NormedAlgebra ℚ_[ℓ] K] [InC K] {n k : ℕ} {S : Type} {f g : Curve} {ρ : ℝ}

def elementT : Curve := fn (unity : Roots ℂ_[ℓ])
theorem Roots.fn_unity : fn (unity : Roots K) = elementT := by rw [← Roots.fn_up, Roots.up_unity, elementT]
@[simp] theorem Roots.fn_eq_zero {x : Roots K} : fn x = 0 ↔ x = 0 := map_eq_zero_iff _ Roots.fn_injective
@[simp] theorem elementT_ne_zero : elementT ≠ 0 := fun h => by have := Roots.size_unity (K := ℂ_[ℓ]); rw [Roots.fn_eq_zero.1 h] at this; simp [Roots.size] at this
@[simp] theorem theta_tElement_eq_zero : elementT.theta = 0 := by simp [elementT]

def graded (k : ℕ) : Submodule ℚ_[ℓ] Curve := LinearMap.eqLocus Curve.frob.toLinearMap (LinearMap.mulLeft _ (ℓ ^ k))
theorem mem_graded : f ∈ graded k ↔ f.frob = ℓ ^ k * f := .rfl
theorem fn_mem_graded (x : Roots K) : fn x ∈ graded 1 := by simp [mem_graded]

theorem graded_of_mul {r} (h : elementT ^ r * f ∈ graded (r + k)) : f ∈ graded k := by
  have : (ℓ : Curve) ≠ 0 := by rw [← map_natCast (algebraMap ℚ_[ℓ] Curve), map_ne_zero]; exact NeZero.ne _
  rw [mem_graded, map_mul, map_pow, elementT, Roots.frob_fn, ← elementT] at h
  exact mem_graded.2 (mul_left_cancel₀ (pow_ne_zero r (mul_ne_zero this elementT_ne_zero)) (h.trans (by ring)))

theorem tElement_dvd_of_theta_eq_zero (h : f ∈ graded k) (o : f.theta = 0) : elementT ∣ f :=
  Roots.fn_dvd (Roots.fn_eq_zero.not.1 elementT_ne_zero) h (by simpa [Roots.leg_unity_eq])

theorem tElement_pow_dvd_of_dvd_mul {r} (h : f ∈ graded (r + k)) (o : g.theta ≠ 0) (d : elementT ^ r ∣ g * f) : elementT ^ r ∣ f := by
  induction r generalizing f with
  | zero => simp
  | succ r i =>
    obtain ⟨f, rfl⟩ := tElement_dvd_of_theta_eq_zero h (by simpa [o] using map_dvd Curve.theta d)
    rw [pow_succ'] at d ⊢; rw [mul_left_comm] at d; rw [mul_dvd_mul_iff_left elementT_ne_zero] at d ⊢
    exact i (graded_of_mul (r := 1) (by rwa [pow_one, ← add_assoc, add_comm 1])) d

namespace Roots
variable {x y : Roots K}
def height (x : Roots K) : ℝ≥0 := gauss 1 (fn x)
@[simp] theorem height_up : (up x).height = x.height := by simp [height]
@[simp] theorem height_eq_zero : x.height = 0 ↔ x = 0 := by rw [height, gauss_eq_zero one_pos, fn_eq_zero]
@[simp] theorem height_zero : (0 : Roots K).height = 0 := by simp
theorem height_le_iff : x.height ≤ y.height ↔ ‖x‖ ≤ ‖y‖ := gauss_fn_le_iff one_pos
theorem gauss_smul (p : 0 < ρ) (c : ℚ_[ℓ]) (f : Curve) : gauss ρ (c • f) = ‖c‖₊ ^ ρ * gauss ρ f := by rw [Algebra.smul_def, map_mul, gauss_algebraMap p]
theorem height_smul (c : ℚ_[ℓ]) : (c • x).height = ‖c‖₊ * x.height := by simp [height, gauss_smul]
theorem height_add_le {C} (a : x.height ≤ C) (b : y.height ≤ C) : (x + y).height ≤ C := by rw [height, map_add]; exact Valuation.map_add_le _ a b
theorem unity_ne : (unity : Roots K) ≠ 0 := by rw [Ne, ← fn_eq_zero, fn_unity]; exact elementT_ne_zero
theorem height_unity_pos : 0 < (unity : Roots K).height := pos_iff_ne_zero.2 (height_eq_zero.not.2 unity_ne)
variable (K) in
theorem exists_norm_le (C : ℝ≥0) : ∃ r < 1, ∀ x : Roots K, x.height ≤ C → ‖x‖ ≤ r := by
  obtain ⟨c, h⟩ := NormedField.exists_lt_nnnorm ℚ_[ℓ] (C / (unity : Roots K).height)
  rw [div_lt_iff₀ height_unity_pos, ← height_smul] at h
  exact ⟨_, norm_lt_one _, fun x l => height_le_iff.1 (l.trans h.le)⟩

variable (K) in
theorem exists_le_norm {C : ℝ≥0} (p : 0 < C) : ∃ r > 0, ∀ x : Roots K, C ≤ x.height → r ≤ ‖x‖ := by
  obtain ⟨c, q, h⟩ := NormedField.exists_nnnorm_lt ℚ_[ℓ] (div_pos p (height_unity_pos (K := K)))
  rw [lt_div_iff₀ height_unity_pos, ← height_smul] at h
  exact ⟨_, norm_pos_iff.2 (smul_ne_zero (nnnorm_pos.1 q) unity_ne), fun x l => height_le_iff.1 (h.le.trans l)⟩
end Roots

namespace Shtuka
variable (z : Shtuka K n) (a b : Matrix (Fin n) (Fin n) ℚ_[ℓ])

def mat : Matrix (Fin n) (Fin n) Curve := .of fun i j => fn (z.entry i j)
theorem mat_smul : (a • z).mat = (algebraMap _ Curve).mapMatrix a * z.mat := by
  ext; simp [mat, mul_apply, entry_smul, site_apply, Algebra.smul_def]
theorem frob_mat : Curve.frob.toRingHom.mapMatrix z.mat = (ℓ : Curve) • z.mat := by ext; exact Roots.frob_fn _

variable [NeZero n]

theorem exists_base : ∃ y : Roots ℂ_[ℓ], z.mat.det = elementT ^ (n - 1) * fn y := by
  have m : z.mat.det ∈ graded (n - 1 + 1) := (Curve.frob.toRingHom.map_det _).trans (by rw [frob_mat]; simp [Nat.sub_add_cancel NeZero.one_le])
  obtain ⟨a, c, k, o, h⟩ : ∃ (a : Curve) (c : Fin n → Curve) (k : Fin n), a.theta ≠ 0 ∧ ∀ i j, elementT ∣ a * z.mat i j - c i * z.mat k j := by
    by_cases! h : ∀ i j, log (z.entry i j) = 0
    · exact ⟨1, 0, 0, by simp, fun i j => by simpa [mat] using tElement_dvd_of_theta_eq_zero (fn_mem_graded (z.entry i j)) (by simp [h])⟩
    obtain ⟨k, l, h⟩ := h
    exact ⟨z.mat k l, (z.mat · l), k, by simpa [mat], fun i j => tElement_dvd_of_theta_eq_zero (k := 2) (by simp [mem_graded, mat]; ring)
      (by simpa [mat, sub_eq_zero, mul_comm] using congrArg toC (z.minor i k j l))⟩
  obtain ⟨f, e⟩ := tElement_pow_dvd_of_dvd_mul m (g := a ^ (n - 1)) (by simp [o]) (by simpa using pow_dvd_mul_det h)
  obtain ⟨y, rfl⟩ := Roots.exists_fn (f := f) (by rw [e] at m; simpa [mem_graded] using graded_of_mul m)
  exact ⟨y, e⟩

def base : Roots ℂ_[ℓ] := z.exists_base.choose
theorem det_mat : z.mat.det = fn (unity : Roots ℂ_[ℓ]) ^ (n - 1) * fn z.base := z.exists_base.choose_spec
theorem det_eq : z.mat.det = elementT ^ (n - 1) * fn z.base := z.det_mat
attribute [irreducible] base
theorem base_eq {z : Shtuka K n} {y} (h : z.mat.det = elementT ^ (n - 1) * fn y) : z.base = y :=
  Roots.fn_injective (mul_left_cancel₀ (pow_ne_zero _ elementT_ne_zero) (z.det_eq.symm.trans h))
theorem base_smul : (a • z).base = a.det • z.base := base_eq <| by
  rw [mat_smul, det_mul, ← RingHom.map_det, det_eq, map_smul, Algebra.smul_def, mul_left_comm]
@[simp] theorem base_transpose : z.transpose.base = z.base := base_eq ((det_transpose z.mat).trans z.det_eq)
omit [NeZero n] in @[simp] theorem mat_up : z.up.mat = z.mat := by simp [mat]
@[simp] theorem base_up : z.up.base = z.base := base_eq (by rw [mat_up, det_eq])
@[simp] theorem base_torsion : (torsion K b).base = b.det • unity := base_eq <| by
  rw [show (torsion K b).mat = elementT • (algebraMap _ Curve).mapMatrix b by ext; simp [mat, torsion, Roots.fn_unity, Algebra.smul_def, mul_comm],
    det_smul, ← RingHom.map_det, map_smul, Algebra.smul_def, Roots.fn_unity, Fintype.card_fin, ← pow_sub_one_mul (NeZero.ne n)]; ring
omit [NeZero n] in
theorem mat_diag (k : Fin n) (y : Roots K) : (diag k y).mat = diagonal fun i => if i = k then fn y else elementT := by
  ext i j; simp only [mat, diag, diagonal, of_apply]; split_ifs <;> simp [Roots.fn_unity]
@[simp] theorem base_diag (k : Fin n) (y : Roots K) : (diag k y).base = Roots.up y := base_eq <| by
  simp [mat_diag, prod_ite, filter_ne', filter_eq', mul_comm]

end Shtuka
end SteinbergForms.Leaf
