import GaussianModel.SteinbergRankThree.GaussPoints.PeriodicPointCount.Kernel
import GaussianModel.SteinbergRankThree.GaussPoints.PeriodicPointCount.PeriodicPoints.Defs
import GaussianModel.SteinbergRankThree.GaussPoints.Place.Basic
import GaussianModel.SteinbergRankThree.Separation.Defs

noncomputable section
namespace SteinbergRankThree.Gauss
open GaussianFoundations GaussianFoundations.Galois Maass Filter Topology RankTwoForms RankTwoForms.ValuedField Separation.Tubes Matrix SteinbergRankThree.Gauss.Count
open scoped MatrixGroups Pointwise

variable [Datum] {Z : Flow} {K : Lin} [Tensor K] [Complete K] {W : Weil Z} {σ : Action Z K} {𝓜 : Model W σ} {X : 𝓜.Fn.Sub Unit} {ε : ℝ}

namespace Place
variable (x : Place W σ)

def Φ : x.pairs := x.shift (G.toGt (x.s.sl (Separation.slope x.p)⁻¹)) * x.frobPair ^ 3

theorem central_Φ : x.Φ.1.2 ∈ central.range := by
  let f : Scal := 1 + x.s.idem * trd (x.s.single (Matrix.single 0 0 (x.p - 1)))
  have k : algebraMap _ Addr f = 1 + x.s.single ((x.p : ℚ_[x.p]) • 1 - 1) := by
    rw [map_add, map_one, map_mul, ← Algebra.smul_def, ← x.s.single_mat, x.s.mat_algebraMap, ← x.s.trace_mat, x.s.mat_single]
    simp [Algebra.algebraMap_eq_smul_one, sub_smul]
  have e : x.Φ.1.2.1 = algebraMap _ _ f := by
    change (x.s.gl (Separation.slope x.p)⁻¹.toGL * x.s.gl (firstGL x.ϖ) ^ 3).1 = _
    rw [k, ← map_pow, ← map_mul, x.s.val_gl]; congr 3
    rw [map_inv, Units.val_mul, Units.inv_mul_eq_iff_eq_mul, SpecialLinearGroup.coe_GL_coe_matrix]
    have : (x.p : ℚ_[x.p]) ≠ 0 := mod_cast x.prime.out.ne_zero
    ext i j; fin_cases i <;> fin_cases j <;> simp [Separation.slope, firstGL, diagonal_pow, x.ϖ_eq, this]; ring
  have u : IsUnit (f ^ 3) := by simpa [unitReducedNorm₂, e] using (unitReducedNorm₂ x.Φ.1.2).isUnit
  exact ⟨((isUnit_pow_iff three_ne_zero).1 u).unit, Units.ext e.symm⟩

def frobenius : centre W := ⟨⟨x.Φ.1, x.Φ.2.1⟩, x.central_Φ⟩

end Place

variable {x : Place W σ} (𝓢 : Setting 𝓜 x)

namespace Count

def integral : Set Gt := G.toGt '' {g | g.1.1 - 1 ∈ Addr.multiples 1}

end Count

end SteinbergRankThree.Gauss
