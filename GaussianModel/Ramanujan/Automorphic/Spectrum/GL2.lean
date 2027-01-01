import GaussianModel.Ramanujan.Automorphic.Spectrum.Main
import GaussianModel.RankTwo.Automorphic.EigenformExistence.HeckeCosets

noncomputable section
namespace RamanujanBound.Cusp
open NumberField MeasureTheory GaussianFoundations.Ideles RamanujanBound.Statement Spectrum Automorphic.Existence
open Automorphic hiding GA
open Matrix.GeneralLinearGroup (upperRightHom)
open RankTwoForms.Statement (diagonalGL Eigenform)
variable {E : Type} [Field E] [NumberField E] {v : Place E} {φ : GA 2 E → ℂ} {α : Fin 2 → ℂ} {ϖ : (v.adicCompletion E)ˣ}

namespace Spectrum

theorem localLevel_top : localLevel v ⊤ = maximalCompact 2 v := by
  ext; simp only [mem_localLevel_top, Bounded.mem_maximalCompact, mem_integers, forall_and]

theorem orbit_eq (u : ‖ϖ.1‖ = (pnorm v : ℝ)⁻¹) :
    MulAction.orbit (maximalCompact 2 v) (QuotientGroup.mk (heckeMatrix ϖ 1) : _ ⧸ maximalCompact 2 v) = .range fun i => QuotientGroup.mk (coset ϖ i) := by
  rw [show heckeMatrix ϖ 1 = diagonalGL ϖ 1 from Units.ext (Matrix.ext fun i j => by fin_cases i <;> fin_cases j <;> rfl)]
  have mem (i) : QuotientGroup.mk (coset ϖ i) ∈ MulAction.orbit (maximalCompact 2 v) (QuotientGroup.mk (diagonalGL ϖ 1) : _ ⧸ maximalCompact 2 v) := by
    obtain _ | b := i
    · have m : Matrix.GeneralLinearGroup.swap _ 0 1 ∈ maximalCompact 2 v := ⟨_, Matrix.GeneralLinearGroup.map_swap ..⟩
      refine ⟨⟨_, m⟩, .trans (congrArg QuotientGroup.mk (Units.ext ?_)) (QuotientGroup.mk_mul_of_mem _ m)⟩
      ext1 i j; fin_cases i <;> fin_cases j <;> simp [coset, Subgroup.smul_def, Matrix.mul_apply, Matrix.swap, Matrix.vecMul, dotProduct]
    · exact ⟨⟨_, localLevel_top.le (upper_mem_localLevel (x := digit b) ((norm_int_le ..).trans (by simp)))⟩, rfl⟩
  refine subset_antisymm ?_ (Set.range_subset_iff.2 mem)
  rw [← MulAction.orbit_eq_iff.2 (mem none)]
  rintro _ ⟨k, rfl⟩
  obtain ⟨σ, h⟩ := exists_perm u (localLevel_top.ge k.2)
  exact ⟨_, QuotientGroup.eq.2 (localLevel_top.le (h none))⟩

end Spectrum

end RamanujanBound.Cusp
