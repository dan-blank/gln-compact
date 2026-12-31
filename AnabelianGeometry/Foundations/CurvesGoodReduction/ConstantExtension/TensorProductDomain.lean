import Mathlib
import AnabelianGeometry.Foundations.CurvesGoodReduction.ConstantExtension.Existence

noncomputable section

namespace PadicSections
namespace V

open B Polynomial
open scoped TensorProduct

section
variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] (A : IntermediateField K Ω)

theorem natDegree_minpoly_eq_of_algebraicallyClosedIn (hA : ∀ a : A, IsIntegral K a → a ∈ Set.range (algebraMap K A)) {α : Ω}
    (hα : IsIntegral K α) : (minpoly A α).natDegree = (minpoly K α).natDegree := by
  have hf := minpoly.monic hα
  have hαA : IsIntegral A α := hα.tower_top
  have hg := minpoly.monic hαA
  have hd : minpoly A α ∣ (minpoly K α).map (algebraMap K A) := by
    apply minpoly.dvd
    rw [aeval_map_algebraMap, minpoly.aeval]
  have hl := integralClosure.mem_lifts_of_monic_of_dvd_map A hf hg hd
  have hl' : minpoly A α ∈ lifts (algebraMap K A) := by
    rw [lifts_iff_coeff_lifts] at hl ⊢
    intro n
    obtain ⟨⟨y, hy⟩, hy'⟩ := hl n
    have hyi : IsIntegral K y := hy
    rw [← hy']
    exact hA y hyi
  obtain ⟨q, hq, hqd, hqm⟩ := lifts_and_natDegree_eq_and_monic hl' hg
  have h1 : (minpoly K α).natDegree ≤ q.natDegree := by
    have hq0 : aeval α q = 0 := by
      rw [← aeval_map_algebraMap A, hq, minpoly.aeval]
    exact natDegree_le_of_dvd (minpoly.dvd K α hq0) hqm.ne_zero
  have h2 : (minpoly A α).natDegree ≤ (minpoly K α).natDegree := by
    have := natDegree_le_of_dvd hd ((hf.map _).ne_zero)
    rwa [hf.natDegree_map] at this
  omega


theorem linearDisjoint_adjoin_simple_of_isIntegral (hA : ∀ a : A, IsIntegral K a → a ∈ Set.range (algebraMap K A)) {α : Ω}
    (hα : IsIntegral K α) : (IntermediateField.adjoin K {α}).LinearDisjoint A := by
  let pb := IntermediateField.adjoin.powerBasis hα
  have hdim : (minpoly A α).natDegree = pb.dim := by
    rw [natDegree_minpoly_eq_of_algebraicallyClosedIn A hA hα, IntermediateField.adjoin.powerBasis_dim]
  refine IntermediateField.LinearDisjoint.of_basis_left pb.basis ?_
  have hli := (linearIndependent_pow (K := A) α).comp (Fin.cast hdim.symm) (Fin.cast_injective _)
  convert hli using 1
  funext i
  simp [pb, PowerBasis.coe_basis, IntermediateField.adjoin.powerBasis_gen]


end


end V
end PadicSections
