import Functoriality.AdmissibleClasses.ExactLifts.MonomialExactness
open NumberField Filter Polynomial
open scoped Classical Pointwise
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace AdmissibleClasses.E.WeakInductionTempered
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicTensorProduct BaseChangeAndInduction LocalLanglandsCorrespondence
open SolubleTowers.N (wS CharacterSystemRestriction IndS)
variable {k E : Fld} [NumberField k] [NumberField E]
theorem system_eq_induced_at_chosenPrime (WS : SolubleTowers.N.WsA) (S : SolubleTowers.N.SyA) (h : k ≤ E) {A : Isob k} {B : Isob E} (v : AutomorphicTensorProduct.Pl k) (e : CharacterInduction.AIv h B A v) :
    wS A (ptV k v).P = IndS k E (wS B) (ptV k v).P := by
  have hP := (ptV k v).max
  have sB := (WS E B 0).1
  have sI := ((S k E h (rank B) 0 (wS B) 0).1 sB).1
  have sA := (WS k A 0).1
  have hv : (PolarisedDeformation.pt k _ hP).v = v :=
    IsDedekindDomain.HeightOneSpectrum.ext ((PolarisedDeformation.pt k _ hP).ov.symm.trans (ptV k v).ov)
  funext g
  by_cases hg : g ∈ WW k (ptV k v).P
  · have D := SolubleTowers.SystemsOfFormsBasic.decomp_g h _ hP (fun w => mv (ptV k v) (ptV E w)) (fun w hw => by
      rw [hv] at hw
      have m := SolubleTowers.N.DeepCharacterCandidates.mv_spec h v w hw
      exact ⟨m.1, by rw [← m.2]; exact (ptV E w).ov⟩) (wS B) sB.2.2 hg
    rw [hv] at D
    show _ = ∑ᶠ t : Gal k ⧸ (Gal E).subgroupOf (Gal k), _
    rw [D, SolubleTowers.N.DeepCharacterCandidates.weilSystem_placePoint_eq_localChar]
    have e' : wI (ptV k v) A = _ := e
    rw [e', Finset.sum_apply]
    refine Finset.sum_congr rfl fun w hw => ?_
    have m := SolubleTowers.N.DeepCharacterCandidates.mv_spec h v w hw
    have hg' : g ∈ (ptV k v).W := hg
    rw [CharacterInduction.InducedCharacter₃, restrictConjCharacter_of_mem hg', inv_inv, ← m.2, SolubleTowers.N.DeepCharacterCandidates.weilSystem_placePoint_eq_localChar]
    rfl
  · rw [SolubleTowers.N.DeepCharacterCandidates.isCharacterSystem_eq_zero_of_not_mem sA hP hg, SolubleTowers.N.DeepCharacterCandidates.isCharacterSystem_eq_zero_of_not_mem sI hP hg]
end AdmissibleClasses.E.WeakInductionTempered
