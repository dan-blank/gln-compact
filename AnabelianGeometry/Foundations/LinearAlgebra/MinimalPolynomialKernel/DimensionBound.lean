import Mathlib
import AnabelianGeometry.Foundations.LinearAlgebra.MinimalPolynomialKernel.EigenspaceBaseChange
noncomputable section
open Polynomial IntermediateField

namespace PadicSections.G.LtL_CNF

variable {F L : Type} [Field F] [Field L] [Algebra F L] {n : ℕ}

theorem eq_zero_of_natDegree_lt_of_aeval_apply_eq_zero (A : Matrix (Fin n) (Fin n) F) (P : F[X]) (hP : Irreducible P) (v : Fin n → F)
    (hv : aeval (Matrix.toLin' A) P v = 0) (hv0 : v ≠ 0) (G : F[X]) (hG : G.natDegree < P.natDegree)
    (hGv : aeval (Matrix.toLin' A) G v = 0) : G = 0 := by
  by_contra hG0
  have hndvd : ¬ P ∣ G := fun h => by
    have := natDegree_le_of_dvd h hG0
    omega
  obtain ⟨a, b, hab⟩ := (hP.coprime_iff_not_dvd.2 hndvd)
  apply hv0
  have h1 := congrArg (fun q => aeval (Matrix.toLin' A) q v) hab
  simp only [map_add, map_mul, map_one, LinearMap.add_apply, Module.End.mul_apply, hv, hGv,
    map_zero, add_zero, Module.End.one_apply] at h1
  exact h1.symm

theorem linearIndependent_pow_apply_of_irreducible (A : Matrix (Fin n) (Fin n) F) (P : F[X]) (hP : Irreducible P) (v : Fin n → F)
    (hv : aeval (Matrix.toLin' A) P v = 0) (hv0 : v ≠ 0) :
    LinearIndependent F (fun i : Fin P.natDegree => (Matrix.toLin' A ^ (i : ℕ)) v) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  set G : F[X] := ∑ i : Fin P.natDegree, C (c i) * X ^ (i : ℕ) with hGdef
  have hGv : aeval (Matrix.toLin' A) G v = 0 := by
    rw [← hc, hGdef, map_sum, LinearMap.sum_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_mul, aeval_C, map_pow, aeval_X, Module.End.mul_apply, Module.algebraMap_end_apply]
  have hG : G = 0 := by
    by_cases hG0 : G = 0
    · exact hG0
    · refine eq_zero_of_natDegree_lt_of_aeval_apply_eq_zero A P hP v hv hv0 G ?_ hGv
      rw [natDegree_lt_iff_degree_lt hG0]
      exact degree_sum_fin_lt c
  intro i
  have := congrArg (fun q => q.coeff (i : ℕ)) hG
  simpa [hGdef, finsetSum_coeff, coeff_C_mul, coeff_X_pow, Fin.val_inj] using this


end PadicSections.G.LtL_CNF
