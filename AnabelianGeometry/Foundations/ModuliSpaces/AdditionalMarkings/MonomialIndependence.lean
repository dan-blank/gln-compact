import Mathlib
import AnabelianGeometry.Foundations.Curves.UltraproductPicard.DivisorLemmas
import AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.BasicProperties
import AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.PrincipalDegreeZero
import AnabelianGeometry.Foundations.Curves.Curves.RiemannRoch.AlgebraicallyClosed
import AnabelianGeometry.Foundations.Curves.ConstantExtension.PlaceExtension
import AnabelianGeometry.Foundations.Curves.ConstantExtension.LinearDisjointness
import AnabelianGeometry.Foundations.Curves.ConstantExtension.RiemannRochDimension
import AnabelianGeometry.Foundations.ModuliSpaces.TowerGroups.Unipotence
import AnabelianGeometry.Foundations.ModuliSpaces.DefinableFamilies.LevelKernel
import AnabelianGeometry.Foundations.Families.CurveModels.PrincipalDivisorFamilies
import ForMathlib.Compatibility.MemLp

namespace PadicSections
namespace G
namespace AdditionalMarkingTuples
open B HR LabelledCurveModuli
noncomputable section

theorem linearIndependent_pow_fin_of_transcendental₂ {K F : Type} [Field K] [Field F] [Algebra K F] {x : F} (hx : Transcendental K x) (N : ℕ) :
    LinearIndependent K (fun m : Fin N => x ^ (m : ℕ)) := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro g hg i
  have hp : Polynomial.aeval x (∑ m : Fin N, Polynomial.monomial (m : ℕ) (g m)) = 0 := by
    simp only [map_sum, Polynomial.aeval_monomial]
    rw [← hg]
    exact Finset.sum_congr rfl fun m _ => (Algebra.smul_def _ _).symm
  have h0 := (transcendental_iff.1 hx) _ hp
  have h1 := congrArg (fun p => Polynomial.coeff p (i : ℕ)) h0
  simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_monomial, Polynomial.coeff_zero] at h1
  rwa [Finset.sum_eq_single i (fun b _ hb => if_neg (fun h => hb (Fin.ext h))) (by simp), if_pos rfl] at h1

theorem transcendental_of_linearIndependent_pow_fin {K F : Type} [Field K] [Field F] [Algebra K F] {x : F}
    (h : ∀ N, LinearIndependent K (fun m : Fin N => x ^ (m : ℕ))) : Transcendental K x := by
  rw [transcendental_iff]
  intro p hp
  have hl := Fintype.linearIndependent_iff.1 (h (p.natDegree + 1)) (fun m => p.coeff m) (by
    rw [Polynomial.aeval_eq_sum_range] at hp
    rw [Fin.sum_univ_eq_sum_range (fun m => p.coeff m • x ^ m)]
    exact hp)
  ext m
  rw [Polynomial.coeff_zero]
  by_cases hm : m < p.natDegree + 1
  · exact hl ⟨m, hm⟩
  · exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)

end
end AdditionalMarkingTuples
end G
end PadicSections
