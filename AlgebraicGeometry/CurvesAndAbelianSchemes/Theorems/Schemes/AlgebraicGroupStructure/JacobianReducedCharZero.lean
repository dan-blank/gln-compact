import AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.GoodReductionJacobian.RelativeGroupLawBaseChange
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.AlgebraicGroupStructure.JacobianIdentityStalkReducedCharZero
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.AlgebraicGroupStructure.JacobianReducedOfIdentityStalk
namespace FermatProofs.S_GoodReductionJacobian_RelativeGroupLaw_isReduced_of_charZero


open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian

theorem solution
    (k : Type) [Field k] [CharZero k] {G : Scheme.{0}} (g : G ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType g]
    (L : RelativeGroupLaw k g) :
    IsReduced G := by
  let K : Type := AlgebraicClosure k
  let ι : Spec (CommRingCat.of K) ⟶ Spec (CommRingCat.of k) := Spec.map (CommRingCat.ofHom (algebraMap k K))
  let L' : RelativeGroupLaw K (RelativeGroupLaw.baseChangeStr ι g) := L.baseChange ι
  have : LocallyOfFiniteType (RelativeGroupLaw.baseChangeStr ι g) := by
    dsimp only [RelativeGroupLaw.baseChangeStr]; infer_instance
  have he := GoodReductionJacobian.RelativeGroupLaw.isReduced_stalk_one_of_charZero K (RelativeGroupLaw.baseChangeStr ι g) L'
  have hred : IsReduced (RelativeGroupLaw.baseChangeScheme ι g) :=
    GoodReductionJacobian.RelativeGroupLaw.isReduced_of_isReduced_stalk_one_of_isAlgClosed K (RelativeGroupLaw.baseChangeStr ι g) L' he

  have : Flat g := inferInstance
  have : QuasiCompact ι := inferInstance
  have : IsSchemeTheoreticallyDominant ι := by
    rw [isSchemeTheoreticallyDominant_iff_isDominant]
    infer_instance
  have : IsSchemeTheoreticallyDominant (pullback.fst g ι) := inferInstance
  have : QuasiCompact (pullback.fst g ι) := inferInstance
  have : IsReduced (pullback g ι) := hred
  exact IsSchemeTheoreticallyDominant.isReduced (pullback.fst g ι)
end S_GoodReductionJacobian_RelativeGroupLaw_isReduced_of_charZero
end FermatProofs
section


open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian

theorem GoodReductionJacobian.RelativeGroupLaw.isReduced_of_charZero
    (k : Type) [Field k] [CharZero k] {G : Scheme.{0}} (g : G ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType g]
    (L : RelativeGroupLaw k g) :
    IsReduced G := by p2m_exact_reverting @_root_.FermatProofs.S_GoodReductionJacobian_RelativeGroupLaw_isReduced_of_charZero.solution
end
