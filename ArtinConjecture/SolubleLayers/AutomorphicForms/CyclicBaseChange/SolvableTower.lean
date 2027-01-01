import ArtinConjecture.SolubleLayers.AutomorphicForms.CyclicBaseChange.CyclicStep
import ArtinConjecture.GaloisFields.Statements.RamifiedPlaces.SumOfCharacters
import ArtinConjecture.GaloisFields.Assembly.CyclicBaseChange.Prerequisites
import ArtinConjecture.GaloisFields.AutomorphicForms.FiniteComponents.Main
import ArtinConjecture.GaloisFields.HeckeAlgebras.SatakeData.WeakTransfers
open NumberField Filter
namespace ArtinSoluble.X.CyclicBaseChange₂.Tower

open AutomorphicTensorProduct CharactersWithLocalConditions
open BaseChangeAndInduction (isobaricInfinitesimalCharacter)
variable {k K : Fld} [NumberField k] [NumberField K] {A : Isob k} {A' : Isob K} {h : k ≤ K}

theorem exists_exact {n} {k K : Fld} (t : SolubleTowers.PrimeCyclicTowerLe n k K) : ∀ [NumberField k] [NumberField K] (h : k ≤ K) (A : Isob k), CyclicBaseChange.C.TCx k → AutomorphicTensorProduct.Unit A →
    ∃ A', AutomorphicTensorProduct.Unit A' ∧ WBC h A A' ∧ TotallyRealFunctoriality.IsWeilRestriction A A' ∧ ∀ φ, isobaricInfinitesimalCharacter A' φ = isobaricInfinitesimalCharacter A (φ.comp (AutomorphicRepresentationsGL.incl h)) := by
  have l := ArtinGalois.EJ.jLent_holds.2.1
  induction t with
  | refl n k =>
    intro _ _ h A _ u
    refine ⟨A, u, .of_forall fun w => by rw [((AutomorphicTensorProduct.splitF k k k le_rfl le_rfl).2.2.2.1 w).1, BaseChangeAndInduction.LocalBaseChange₃.fd_refl w]; simp, fun P hP => funext fun g => ?_, fun _ => rfl⟩
    by_cases m : g ∈ (PolarisedDeformation.pt k P hP).W <;> simp [WeilDeligneTheory.restrictConjCharacter, WeilDeligneTheory.subgroupExtendByZero₃, m]
    exact LocalLanglandsCorrespondence.ParameterRestrictionInduction₂.paramChar_eq_zero_of_not_mem _ m
  | step n k k' K d s σ η C t hd ih =>
    intro _ _ h A tc u
    have le := (SolubleTowers.twF.1 _ _ _ t).1
    have tc' := CyclicBaseChange.C.SolubleTransferFields.upC _ _ le inferInstance tc
    obtain ⟨B, uB, wB, rB, iB⟩ := ih le A tc u
    obtain ⟨A', u', w⟩ := SolubleTowers.N.FiniteQuotientAverages.exists_unitary_weakBaseChange₂ l.inn (l.ac k' K d s σ η C hd tc').2.1 B uB
    have inf := CyclicBaseChange.C.infCharCompatibility_of_arthurClozel CyclicBaseChange.C.SolubleTransferFields.upC l.inn (ClosedImplications.SO.M.infO ModusPonensForm.ga1) (ClosedImplications.AutomorphicImplications.C.auxiliary_case_of_hypotheses ModusPonensForm.ga1 CyclicBaseChange.C.centralCharacter_aux_statement) SolubleTowers.M.qe SolubleTowers.cmp SolubleTowers.twF
    refine ⟨A', u', BaseChangeAndInduction.weakBaseChange_trans₃ wB w, fun P hP => funext fun g => ?_, fun φ => ((inf k' K d s σ η C hd tc' B A' uB u').1 w φ).trans (iB _)⟩
    rw [restriction_of_weakBaseChange C hd ((CyclicBaseChange.C.SolubleTransferFields.totallyComplex_iff_isTotallyComplex k').1 tc') uB u' w P hP, rB P hP]
    by_cases m : g ∈ (PolarisedDeformation.pt K P hP).W; swap; simp [WeilDeligneTheory.restrictConjCharacter, WeilDeligneTheory.subgroupExtendByZero₃, m]
    have : g ∈ (PolarisedDeformation.pt k' P hP).W := ((LocalCoefficients.Loc.WeilGroupRankOne.weil.sub (PolarisedDeformation.pt k' P hP) (PolarisedDeformation.pt K P hP) ⟨C.le, rfl⟩).1.le m).1
    simp [WeilDeligneTheory.restrictConjCharacter, WeilDeligneTheory.subgroupExtendByZero₃, m, this]

variable (u : AutomorphicTensorProduct.Unit A) (u' : AutomorphicTensorProduct.Unit A')
include u u'

open LocalLanglandsCorrespondence.ParameterRestrictionInduction₂ WeilDeligneTheory in
theorem par_fin (e : TotallyRealFunctoriality.IsWeilRestriction A A') {v w} (o : und h w = v) : LocalLanglandsCorrespondence.isobaricParamAtPlace A' w = AutomorphicRepresentationsGL.resP _ _ (mv (ptV k v) (ptV K w)) (LocalLanglandsCorrespondence.isobaricParamAtPlace A v) := by
  have l := ArtinGalois.EJ.jLent_holds.2.1
  have q := LocalLanglandsCorrespondence.CharacterInduction.pointOver_placeConjugator (BaseChangeAndInduction.mem_placesOver₆.2 o)
  exact par_eq LocalLanglandsCorrespondence.exP (smooth_parI (LocalLanglandsCorrespondence.uniP_of_in l.inn) l.auxiliaryHypotheses₃.sch u' w) (smooth_parameter_restrict (smooth_parI (LocalLanglandsCorrespondence.uniP_of_in l.inn) l.auxiliaryHypotheses₃.sch u v))
    ((TotallyRealModularity.QuadraticExtensionCharacter.bcw l.auxiliaryHypotheses₃.sch LocalLanglandsCorrespondence.M.rt e (BaseChangeAndInduction.mem_placesOver₆.2 o)).trans ((LocalLanglandsCorrespondence.parameterRestrictionInduction_holds _ _ _ q.1 q.2 q.3).1 _).1.symm)

end ArtinSoluble.X.CyclicBaseChange₂.Tower
