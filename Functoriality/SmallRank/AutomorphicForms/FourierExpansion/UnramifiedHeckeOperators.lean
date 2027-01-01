import Functoriality.SmallRank.HarmonicAnalysis.WeilRepresentation.GroupChunk
import Functoriality.SmallRank.PadicGroups.SmoothRepresentations.SchurLemmaHeisenberg
import Functoriality.SmallRank.RepresentationTheory.SchurFunctions.JacobiTrudi
import Functoriality.SmallRank.Adeles.AdelicGroups.MatrixGroups
section
open NumberField IsDedekindDomain Matrix Filter Topology MeasureTheory
noncomputable section
namespace LocalHarmonicAnalysis.Four
open SymplecticTransfer AdelicSymplecticBasics WhittakerFunctionals
variable {F : Type} [Field F] [NumberField F] {n : ℕ} {v : Pl F}
theorem sum_translate_eq_card_mul_integral {X : Type} [AddCommGroup X] [Module ℂ X] {ξ : GL (Fin n) (Fv F v) → X} (h : FSmooth ξ) :
    ∃ (T : Finset (IntegralGLSubgroup v (Fin n))), T.Nonempty ∧ (∀ k ∈ IntegralGLSubgroup v (Fin n), rt k (∑ t ∈ T, rt t.1 ξ) = ∑ t ∈ T, rt t.1 ξ) ∧
      ∀ (L : (GL (Fin n) (Fv F v) → X) →ₗ[ℂ] ℂ) g, L (rt g (∑ t ∈ T, rt t.1 ξ)) =
        T.card * ∫ k : IntegralGLSubgroup v (Fin n), L (rt (g * k) ξ) ∂normalizedHaar _ Set.univ := by
  obtain ⟨T, h1, -, h2⟩ := integral_avg (μ := normalizedHaar (IntegralGLSubgroup v (Fin n)) Set.univ) (J := (stab ξ).comap (IntegralGLSubgroup v _).subtype)
    (IsOpen.preimage continuous_subtype_val h)
  have k : ∀ (L : (GL (Fin n) (Fv F v) → X) →ₗ[ℂ] ℂ) g, L (rt g (∑ t ∈ T, rt t.1 ξ)) =
      T.card * ∫ k : IntegralGLSubgroup v (Fin n), L (rt (g * k) ξ) ∂normalizedHaar _ Set.univ := fun L g => by
    rw [h2 _ fun b j hj => by rw [Subgroup.coe_mul, ← mul_assoc, rightTranslate_mul₂, show rt j.1 ξ = ξ from hj], rightTranslate_sum, map_sum,
      Complex.real_smul, ← mul_assoc]
    simp [rightTranslate_rightTranslate, h1.card_pos.ne']
  refine ⟨T, h1, fun κ hκ => ?_, k⟩
  rw [← sub_eq_zero, ← Module.forall_dual_apply_eq_zero_iff ℂ]
  intro L
  have := k L 1
  rw [rightTranslate_one₃] at this
  rw [map_sub, k, this, ← integral_mul_left_eq_self (fun k : IntegralGLSubgroup v (Fin n) => L (rt (1 * k) ξ)) ⟨κ, hκ⟩]
  simp
end LocalHarmonicAnalysis.Four
end
end
