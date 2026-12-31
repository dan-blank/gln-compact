import AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part24.Lemmas.Part01
import AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyThree.Part19.Part49
import AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwenty.Section02.Part05

noncomputable section
namespace ProPGrothendieck.CurveTowers.X
open Multiplicative ProPGrothendieck.CurveTowers.T
open ProPGrothendieck.CurveTowers.W (Lw)
open ProPGrothendieck.CurveTowers.V (HasRamifiedLayersOver)
open ProPGrothendieck.CurveTowers.X.E (NormsSupportedOn SurjectsOntoAllLevelsOver FreeClassesOnHighLevels LevelSubgroupAt ConjugatesIndependentOn)
theorem gr_tr {G A : Type*} [Group G] [CommGroup A] {N : Subgroup G} [N.Normal] [N.FiniteIndex] (φ : N →* A) (x : N) :
    ∃ (s : Finset (G ⧸ N)) (r : G ⧸ N → G), (∀ q, q ∈ s) ∧ (∀ q, ((r q : G) : G ⧸ N) = q) ∧ φ.transfer (x : G) = ∏ q ∈ s, φ (MulAut.conjNormal (r q)⁻¹ x) := by
  classical
  let T : N.LeftTransversal := default
  refine ⟨@Finset.univ _ N.fintypeQuotientOfFiniteIndex, fun q => (T.2.leftQuotientEquiv q : G), fun q => @Finset.mem_univ _ N.fintypeQuotientOfFiniteIndex q, fun q => T.2.quotientGroupMk_leftQuotientEquiv q, ?_⟩
  rw [MonoidHom.transfer_def φ T, Subgroup.leftTransversals.diff]
  refine Finset.prod_congr rfl fun q _ => congrArg φ (Subtype.ext ?_)
  have hq : (x : G)⁻¹ • q = q := by
    induction q using QuotientGroup.induction_on with
    | H g => exact QuotientGroup.eq.2 (by simpa [mul_assoc] using (inferInstance : N.Normal).conj_mem x x.2 g⁻¹)
  show ((T.2.leftQuotientEquiv q : G))⁻¹ * (((x : G) • T).2.leftQuotientEquiv q : G) = ((T.2.leftQuotientEquiv q : G))⁻¹ * x * ((T.2.leftQuotientEquiv q : G))⁻¹⁻¹
  rw [Subgroup.smul_apply_eq_smul_apply_inv_smul, hq, inv_inv, smul_eq_mul, mul_assoc]
end ProPGrothendieck.CurveTowers.X
