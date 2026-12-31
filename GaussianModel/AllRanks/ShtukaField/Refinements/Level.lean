import GaussianModel.AllRanks.ShtukaField.Refinements.Defs
import Mathlib.Topology.Algebra.Semigroup

noncomputable section
namespace Grand.Far
open Filter Topology 𝔸 Matrix Function

variable {n N : ℕ} {g g' : GL (Fin n) 𝔸} {M : Matrix (Fin n) (Fin n) ℤ} {A A' : GL (Fin n) ℝ} {k k' : GL (Fin n) Zhat}

abbrev Res (N : ℕ) := Zhat ⧸ Ideal.span {(N : Zhat)}

def res (N : ℕ) : Matrix (Fin n) (Fin n) Zhat →+* Matrix (Fin n) (Fin n) (Res N) := (Ideal.Quotient.mk _).mapMatrix

@[simp] theorem res_int : res N (M.map (↑)) = M.map (↑) := by ext; simp [res]

@[simp] theorem natCast_res : (N : Res N) = 0 := by rw [← map_natCast (Ideal.Quotient.mk _)]; exact Ideal.Quotient.mk_singleton_self _

theorem mk_eq_zero {x : Zhat} : (Ideal.Quotient.mk _ x : Res N) = 0 ↔ x.1 ∈ multiples N := by
  rw [Ideal.Quotient.eq_zero_iff_dvd, mem_multiples]; simp [Dvd.dvd, Subtype.ext_iff, Nat.cast_smul_eq_nsmul, eq_comm]

def lat (A : GL (Fin n) ℝ) (k : GL (Fin n) Zhat) : GL (Fin n) 𝔸 := joinGL A (k.map Zhat.subtype)

@[simp] theorem realGL_lat : realGL (lat A k) = A := realGL_joinGL ..
@[simp] theorem lat_integral : finiteGL (lat A k) ∈ integralGL _ := ⟨k, (finiteGL_joinGL ..).symm⟩
theorem lat_mul : lat A k * lat A' k' = lat (A * A') (k * k') := by simp [lat, joinGL_mul]
theorem exists_lat (h : finiteGL g ∈ integralGL _) : ∃ A k, lat A k = g := let ⟨k, e⟩ := h; ⟨realGL g, k, by rw [lat, e, joinGL_parts]⟩
theorem refines_lat (a : A'.1 * M.map (↑) = A.1) (b : res N k'.1 * M.map (↑) = res N k.1) : Refines N M (lat A k) (lat A' k') :=
  ⟨by simp, by simp, by simpa, fun i j => by
    rw [← res_int, ← map_mul, ← sub_eq_zero, ← map_sub] at b
    simpa [lat, mul_apply] using (mk_eq_zero (x := (k'.1 * M.map (Int.cast : ℤ → Zhat) - k.1) i j)).1 (congrFun₂ b i j)⟩

theorem exists_real_eq (h : M.det ≠ 0) : ∃ B : GL (Fin n) ℝ, B.1 = M.map (↑) :=
  (isUnit_iff_isUnit_det _).2 (by rw [← Int.cast_det]; exact Ne.isUnit (Int.cast_ne_zero.2 h))

namespace Refines
variable (r : Refines N M g g')
include r

theorem mul_left {h : GL (Fin n) 𝔸} (m : finiteGL h ∈ integralGL _) : Refines N M (h * g) (h * g') := by
  constructor <;> simp only [map_mul, Units.val_mul, mul_assoc, ← mul_sub, r.real_eq]
  exacts [mul_mem m r.1, mul_mem m r.2, fun i j => mulVec_mem_of_integral (mem_integralGL.1 m).1 (mem_lattice.2 (r.congr · j)) i trivial]

end Refines

end Grand.Far
