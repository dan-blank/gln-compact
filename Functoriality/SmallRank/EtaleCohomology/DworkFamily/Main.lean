import Functoriality.SmallRank.EtaleCohomology.DworkFamily.RankTwoFibres
import Functoriality.SmallRank.EtaleCohomology.DworkFamily.FibreRepresentation
import Functoriality.SmallRank.EtaleCohomology.DworkFamily.FrobeniusTraces
import Functoriality.SmallRank.EtaleCohomology.DworkFamily.FermatFibre
import Functoriality.SmallRank.EtaleCohomology.DworkFamily.FermatEigenlines
import Functoriality.SmallRank.EtaleCohomology.DworkFamily.FermatLefschetzFormula
import Functoriality.SmallRank.EtaleCohomology.DworkFamily.SpecialisationIsomorphisms
import Functoriality.SmallRank.EtaleCohomology.DworkFamily.SeparatingCharacter
import Functoriality.SmallRank.EtaleCohomology.DworkFamily.SymmetrisedLatticeAction
import Functoriality.SmallRank.GaloisRepresentations.DworkMonodromy.TraceIdentityImpossible
import Functoriality.SmallRank.EtaleCohomology.DworkFamily.GenericFibreModel
section

open CharactersWithLocalConditions AutomorphyLiftingStatement
noncomputable section
namespace DworkFamily.G
namespace FibreFields
open DworkFibreRepresentation
theorem hy : Hy := ⟨symmetrisedLatticeAutTrace_holds eigenProjectorBasicFacts_holds symmetrisedLatticeFree_holds, latticeMatrixMultiplicativity_holds, latticeMatrixContinuity_holds, dwork_cohomology_system_Qbar, pullback_lattice_statement, fibre_galoisAction_statement⟩
variable {l : ℕ} [Fact l.Prime] {M n u : ℕ} (hM : 1 ≤ M) (j : Qb →+* Ql l) (hP : DworkFamily.Par (M + 1) n u) (hl : ¬ l ∣ M + 1)
  (hD : T.SmoothDworkFibreRank l hM n u j) (hF : T.FermatEigenspaceRanks l j)
include hP hl hD
theorem rep : T.DworkFibreIsRep l hM n u j := f_rep hM j hy hP hl hD
theorem unr : T.DworkFibreUnramified l hM n u j := f_unr hM j hy hP hl hD
theorem frob : T.DworkFibreFrobenius l hM n u j := f_frob hM j hy hP hl hD dwork_lefschetz_number
theorem cris : T.DworkFibreCrystalline l hM n u j := f_cris hM j hy hP hl hD
theorem pol : T.DworkFibrePolarised l hM n u j := f_pol hM j hy hP hl hD (symmetrisedLatticePolarisation_holds eigenProjectorBasicFacts_holds)
theorem dworkFibreRational_holds : T.DworkFibreRational l hM n u j := f_rat hM j hy hP hl hD
theorem scale₃ : T.DworkFibreScaling l hM n u j := dwork_fibre_scaling_iso hy hP hl hD
theorem dworkZeroFibreMultiplicative_holds : T.DworkZeroFibreMultiplicative l hM n u j := dworkZeroFibreMultiplicative_of_rank hy hP hl hD
theorem v0R : T.ZeroFibreRestrictsToRep l hM n u j := zeroFibreRestrictsToRep_of_rank hy hP hl hD
theorem v0c : T.ZeroFibreKummerTwistIso l hM n u j := zeroFibreKummerTwistIso_of_rank hy hP hl hD
include hF
theorem eig' : T.ScalingEigenbasisExists l hM n u j := eig hy hP hl hF hD (symmetrisedLatticeEigenbasis_holds eigenProjectorBasicFacts_holds symmetrisedLatticeFree_holds (symmetrisedLatticeAutTrace_holds eigenProjectorBasicFacts_holds symmetrisedLatticeFree_holds))
theorem v0z : T.ZeroFibreRootsOfUnityDiagonal l hM n u j := zeroFibreRootsOfUnityDiagonal_of_rank hy hP hl hD (eig' hM j hP hl hD hF)
theorem fer (J : DworkFamily.Jac l j) (hJ : T.JacobiCharacterOnEigenlines l j J) : T.DworkFibreFermat l hM n u j J :=
  dwork_fermat_fibre_induced hy hP hl hD (eig' hM j hP hl hD hF) (rep hM j hP hl hD) hF J hJ
omit hD
theorem dwork_rank_fermat_fibre : T.FermatFibreRankVanishing l hM n u j := fermat_fibre_rank_vanishing hy hP hl hF
theorem dwork_rank_smooth_fibres : T.SmoothDworkFibreRank l hM n u j := DworkGenericSpecialisation.dwork_rank_vanishing_of_fermat hM hP hl (dwork_rank_fermat_fibre hM j hP hl hF)
end FibreFields
end DworkFamily.G
end
end
section
open CharactersWithLocalConditions AutomorphyLiftingStatement
noncomputable section
namespace DworkFamily.G
namespace T
open DworkFibreRepresentation
def GenericFibreFields (l : ℕ) [Fact l.Prime] {M : ℕ} (hM : 1 ≤ M) (n u : ℕ) (j : Qb →+* Ql l) : Prop :=
  ∃ rhob : DworkFamily.GK → GL (Fin n) (kl l),
    (∀ g h, DworkFamily.ScalesParameterByRootOfUnity (M + 1) n u g → DworkFamily.ScalesParameterByRootOfUnity (M + 1) n u h → rhob (g * h) = rhob g * rhob h) ∧
    (∃ S : Finset DworkFamily.Kb, ∀ g h, DworkFamily.ScalesParameterByRootOfUnity (M + 1) n u g → DworkFamily.ScalesParameterByRootOfUnity (M + 1) n u h → (∀ y ∈ S, g y = h y) → rhob g = rhob h) ∧
    (∀ g, DworkFamily.ScalesParameterByRootOfUnity (M + 1) n u g → ∀ f : ℕ, l ^ f ≡ 1 [MOD M + 1] → (rhob g).val.trace ^ (l ^ f) = (rhob g).val.trace) ∧
    (∀ (t0 : Qb) (p : MoretBaillyTheory.PlaceOverPoint₂ t0), t0 ≠ 0 → t0 ^ (M + 1) ≠ 1 → ∃ X : GL (Fin n) (kl l),
      ∀ g (σ : G), DworkFamily.ScalesParameterByRootOfUnity (M + 1) n u g → MoretBaillyTheory.DecOn p g Set.univ σ →
        rhob g = X * red (R l hM n u j (t0 ^ (M + 1))⁻¹ 1) σ * X⁻¹) ∧
    (∀ p : MoretBaillyTheory.PlaceOverPoint₂ (0 : Qb), ∃ X : GL (Fin n) (kl l),
      ∀ g (σ : G) (z : Qb), DworkFamily.ScalesParameterByRootOfUnity (M + 1) n u g → MoretBaillyTheory.DecOn p g Set.univ σ → g DworkFamily.tt = DworkFamily.kc z * DworkFamily.tt →
        rhob g = X * DworkFamily.rd (V0 l hM n u j σ z) * X⁻¹) ∧
    ∀ (h : DworkFamily.GK) (σ : G) (a : ZMod (M + 1)), DworkFamily.Over h σ → DworkFamily.MemPowersMod (M + 1) n u a → DworkFamily.ActsOnRootsOfUnityByPow (M + 1) σ (-a) →
      h DworkFamily.tt ^ (M + 1) = DworkFamily.tt ^ (M + 1) →
      ∃ lam : DworkFamily.GK → (kl l)ˣ,
        (∀ g g', DworkFamily.ScalesParameterByRootOfUnity (M + 1) n u g → DworkFamily.ScalesParameterByRootOfUnity (M + 1) n u g' → lam (g * g') = lam g * lam g') ∧
        (∀ g, DworkFamily.ScalesParameterByRootOfUnity (M + 1) n u g → lam (h * g * h⁻¹) = lam g) ∧
        (∀ (t0 : Qb) (p : MoretBaillyTheory.PlaceOverPoint₂ t0) g (σ' : G) (b : ZMod l), (t0 = 0 ∨ t0 ^ (M + 1) ≠ 1) → DworkFamily.ScalesParameterByRootOfUnity (M + 1) n u g →
          MoretBaillyTheory.DecOn p g Set.univ σ' → DworkFamily.ActsOnRootsOfUnityByPow l σ' b → (lam g : kl l) * ((b.val : ℕ) : kl l) ^ (M + 1 - 2) = 1) ∧
        ∀ g, DworkFamily.ScalesParameterByRootOfUnity (M + 1) n u g → (rhob (h * g * h⁻¹)).val.trace = (lam g : kl l) * (rhob g)⁻¹.val.trace
end T

open DworkGenericSpecialisation in
theorem gen (l : ℕ) [Fact l.Prime] {M : ℕ} (hM : 1 ≤ M) (n u : ℕ) (j : Qb →+* Ql l) (hp : DworkFamily.Par (M + 1) n u)
    (hl : ¬ l ∣ M + 1) (h0 : T.FermatFibreRankVanishing l hM n u j) : T.GenericFibreFields l hM n u j := by
  refine ⟨residualMonodromy hM l j n u, fun g h hg hh => ?_, residual_monodromy_continuous l hM n u j hp hl h0, fun g hg f hf => trace_residualMonodromy_pow_eq hM hp hl h0 hg f hf,
    fun t0 p a b => residualMonodromy_specialisation hM hp hl h0 t0 p a b, fun p => spec0G hM hp hl h0 p,
    fun h σ a ho ia om hh => residualMonodromy_trace_polarised hM hp hl h0 h σ a ho ia om hh⟩
  change DworkFamily.rd _ = DworkFamily.rd _ * DworkFamily.rd _
  rw [mul_O hM hp hl h0 hg hh, DworkFamily.rd, DworkFamily.rd, DworkFamily.rd, map_mul]

end DworkFamily.G
end
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement

namespace DworkFamily.G

theorem fam : DworkFamily.DworkFamilyAndJacobiCharsExist := by
  intro l _ j
  refine ⟨FermatDiagonalActionJacobiCount.J0 l j, fun N n u hP hl => ?_⟩
  obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by have := hP.three; omega⟩
  have hM : 1 ≤ M := by have := hP.three; omega
  have hF : T.FermatEigenspaceRanks l j := fermat_hypersurface_eigenspaces l j
  have hJ : T.JacobiCharacterOnEigenlines l j (FermatDiagonalActionJacobiCount.J0 l j) := jacobi_character_on_eigenlines l j
  have hD := FibreFields.dwork_rank_smooth_fibres hM j hP hl hF
  obtain ⟨rhob, hmul, hcont, hrat, hspec, hspec0, polarization_condition⟩ := gen l hM n u j hP hl (FibreFields.dwork_rank_fermat_fibre hM j hP hl hF)
  exact ⟨⟨DworkFibreRepresentation.R l hM n u j, DworkFibreRepresentation.V0 l hM n u j, rhob,
    FibreFields.rep hM j hP hl hD, FibreFields.unr hM j hP hl hD, FibreFields.frob hM j hP hl hD,
    FibreFields.cris hM j hP hl hD, FibreFields.pol hM j hP hl hD, FibreFields.dworkFibreRational_holds hM j hP hl hD,
    FibreFields.fer hM j hP hl hD hF (FermatDiagonalActionJacobiCount.J0 l j) hJ, FibreFields.scale₃ hM j hP hl hD,
    FibreFields.dworkZeroFibreMultiplicative_holds hM j hP hl hD, FibreFields.v0R hM j hP hl hD, FibreFields.v0c hM j hP hl hD,
    FibreFields.v0z hM j hP hl hD hF, hmul, hcont, hrat, hspec, hspec0, polarization_condition⟩⟩

end DworkFamily.G

end
