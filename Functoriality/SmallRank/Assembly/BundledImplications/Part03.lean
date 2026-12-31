import Functoriality.SmallRank.Assembly.BundledImplications.Part01
import Functoriality.SmallRank.Assembly.ClosedImplications.Part01
import Functoriality.SmallRank.Assembly.ClosedImplications.Part13
import Functoriality.SmallRank.Assembly.ClosedImplications.Part26
import Functoriality.SmallRank.Assembly.ClosedImplications.Part27
set_option linter.unusedSectionVars false
section
open NumberField IsDedekindDomain Filter
open scoped Classical
set_option linter.unusedVariables false
set_option linter.style.haveILetI false
noncomputable section
namespace TotallyRealModularity.Bx
open CharactersWithLocalConditions AutomorphyLiftingStatement
open AutomorphicRepresentationsGL (Cusp UC incl restrictRealParameterToComplex)
open AutomorphicTensorProduct (cf satI SphI WBC und fd)
open PolarisedDeformation (pt Sph)
variable {k K : Fld} [NumberField k] [NumberField K]
theorem _root_.BundledImplications.L.BundledModularity.BundledBaseChangeRestriction.res_key (hG : _root_.BundledImplications.A2) (h : k ≤ K) (π : UC k) {S : TotallyRealAndCMFunctoriality.FormalIsobaricSum K} (u : TotallyRealAndCMFunctoriality.Unitary S) (hR : TotallyRealAndCMFunctoriality.IsRes h (TotallyRealAndCMFunctoriality.cuspidalLocalParameters π) (TotallyRealAndCMFunctoriality.isobaricLocalParameters S))
    (w : AutomorphicTensorProduct.Pl K) (s : (π.1.2.loc (und h w)).Sph) :
    SphI (toI S) w ∧ satI (toI S) w = (AutomorphicTensorProduct.sat (π.1.2.loc (und h w))).map (· ^ fd h w) := by
  letI := (incl h).toAlgebra
  have hi : RamanujanSelberg.Inc k K := fun _ => rfl
  have e : w.under (𝓞 k) = und h w := HeightOneSpectrum.ext ((AutomorphicTensorProduct.placeBelow_eq_iff₃ h w _).1 rfl)
  have hw : RamanujanSelberg.sph π (w.under (𝓞 k)) := e ▸ s
  obtain ⟨P1, -, -⟩ := RamanujanSelberg.parS (BundledImplications.K.BundledLowRankResults.parU hG) K S
  obtain ⟨o, r⟩ := RamanujanSelberg.unramifiedParameterRestriction_holds k K h hi w
  obtain ⟨r1, r2⟩ := r _ (((BundledImplications.K.BundledLowRankResults.parU hG) k π _).1.1 hw)
  have e' := hR.1 _ w o
  have t := P1 w (e' ▸ r1)
  rw [e', r2, ((BundledImplications.K.BundledLowRankResults.parU hG) k π _).2 hw, e, ← BaseChangeAndInduction.Q.fd_eq h w] at t
  exact spherical_and_satake_toI u t
end TotallyRealModularity.Bx
end
end
section
namespace CyclicBaseChange
namespace T
theorem _root_.BundledImplications.L.BundledAutomorphicImplications.T.op (hG : _root_.BundledImplications.A2) : TotallyRealFunctoriality.Open := (BundledImplications.K.LL.LocalLanglandsResults.op hG)
theorem _root_.BundledImplications.L.BundledAutomorphicImplications.T.reRes (hG : _root_.BundledImplications.A2) : TotallyRealFunctoriality.ReRes := TotallyRealFunctoriality.real_place_restriction (BundledImplications.L.BundledAutomorphicImplications.T.op hG).op4.op3.mb ArchimedeanWhittakerTheory.HeckeCharacterDensity.heckeInfinityTypeDensity_holds RankinSelbergTheory.Main.ms (BundledImplications.L.BundledAutomorphicImplications.T.op hG).aiW (BundledImplications.L.BundledAutomorphicImplications.T.op hG).op4.op3.reI'
theorem _root_.BundledImplications.L.BundledAutomorphicImplications.T.inf (hG : _root_.BundledImplications.A2) : InfinitesimalCharacterBaseChange₂ := infinitesimalCharacterBaseChange_holds (BundledImplications.L.BundledAutomorphicImplications.T.op hG).core.gl (BundledImplications.L.BundledAutomorphicImplications.T.reRes hG)
theorem _root_.BundledImplications.L.BundledAutomorphicImplications.T.one (hG : _root_.BundledImplications.A2) : One := oneOf BaseChangeAndInduction.Main.isobaricStrongMultiplicityOne_holds₂ (BundledImplications.L.BundledAutomorphicImplications.T.op hG).aiW (BundledImplications.L.BundledAutomorphicImplications.T.op hG).bcW (adj (BundledImplications.L.BundledAutomorphicImplications.T.op hG).core.gl BaseChangeAndInduction.Main.poleX) (resInd (BundledImplications.L.BundledAutomorphicImplications.T.op hG).core.gl) totallyRealGaloisClosure_holds (bcF (BundledImplications.L.BundledAutomorphicImplications.T.op hG).core.gl) (BundledImplications.L.BundledAutomorphicImplications.T.inf hG)
end T
open T
theorem _root_.BundledImplications.L.BundledAutomorphicImplications.tb0 (hG : _root_.BundledImplications.A2) : ExactCuspidalBaseChange := tB0 (BundledImplications.L.BundledAutomorphicImplications.T.op hG).op4.op3.supercuspidalCorrespondenceExists_holds (BundledImplications.L.BundledAutomorphicImplications.T.op hG).op4.op3.recT TotallyRealFunctoriality.dict (BundledImplications.L.BundledAutomorphicImplications.T.op hG).op4.op3.op2.smF (BundledImplications.L.BundledAutomorphicImplications.T.op hG).op4.op3.recS (BundledImplications.L.BundledAutomorphicImplications.T.op hG).bcW (BundledImplications.L.BundledAutomorphicImplications.T.op hG).op4.op3.X2' (BundledImplications.L.BundledAutomorphicImplications.T.reRes hG)
  (bcF (BundledImplications.L.BundledAutomorphicImplications.T.op hG).core.gl) (BundledImplications.L.BundledAutomorphicImplications.T.one hG)
end CyclicBaseChange
end
section
namespace TotallyRealModularity
theorem _root_.BundledImplications.L.BundledModularity.baseChangeInductionTraces_of_bundle (hG : _root_.BundledImplications.A2) : BaseChangeInductionTraces := baseChangeInductionTraces_of_inputs (BundledImplications.L.BundledAutomorphicImplications.T.op hG).core.gl
theorem _root_.BundledImplications.L.BundledModularity.adj (hG : _root_.BundledImplications.A2) : CyclicBaseChange.Adj := CyclicBaseChange.adj (BundledImplications.L.BundledAutomorphicImplications.T.op hG).core.gl BaseChangeAndInduction.Main.poleX
end TotallyRealModularity
end
section
open NumberField Filter
open scoped Classical
noncomputable section
namespace QuaternionJacquetLanglands
open CharactersWithLocalConditions (Fld)
open AutomorphicRepresentationsGL (Cusp UC)
theorem _root_.BundledImplications.L.BundledTotallyRealBaseChange.baseChange_totallyReal_of_inputs (hG : _root_.BundledImplications.A2) (gl : BaseChangeAndInduction.Glob) (H : LocalLanglandsCorrespondence.CharacterInduction.Hy) (T : LocalLanglandsCorrespondence.ReciprocityTransport) (tb : CyclicBaseChange.ExactCuspidalBaseChange) : WeightTwoTotallyRealBaseChangeCuspidal := by
  intro F K _ _ _ _ h π hπ
  obtain ⟨τ⟩ : Nonempty (F →+* ℂ) := ⟨(Classical.arbitrary (InfinitePlace F)).embedding⟩
  have hi : ∃ φ, ∃ z ∈ (⟨⟨2, π⟩, two_pos, hπ.1⟩ : UC F).1.2.inf φ, z.re ≠ 0 :=
    ⟨τ, 1 / 2, by rw [(TotallyRealModularity.CentralCharacterSatake.weightTwo_iff_infinitesimalCharacter π hπ.1).1 hπ τ]; simp, by norm_num⟩
  obtain ⟨⟨⟨n, π'⟩, hn0, hu⟩, hn, hW, hR⟩ := tb F K h ⟨⟨2, π⟩, two_pos, hπ.1⟩ Nat.prime_two hi
  obtain rfl : n = 2 := hn
  have hπ' : IsWeightTwo π' := ⟨hu, fun w => (hR.2.1 ⟨w.1.comap (AutomorphicRepresentationsGL.incl h), IsTotallyReal.isReal _⟩ w rfl).trans (hπ.2 _)⟩
  refine ⟨π', hπ', hR, hW, fun w s => ?_, fun v w e he => ?_⟩
  · have k := (BundledImplications.L.BundledModularity.BundledBaseChangeRestriction.res_key hG) h (uc π hπ.1) (S := {(uc π' hπ'.1, 0)})
      (fun p hp => by rw [Multiset.mem_singleton.1 hp]) (by rw [WeakBaseChangeTransfer.recS_singleton]; exact hR) w s
    have e1 : TotallyRealModularity.Bx.toI {(uc π' hπ'.1, (0 : ℝ))} = {AutomorphicTensorProduct.cf π' two_pos} := Multiset.map_singleton _ _
    rw [e1] at k
    refine ⟨k.1 _ (Multiset.mem_singleton_self _), ?_⟩
    rw [← TotallyRealModularity.Bx.satI_singleton₂ π' two_pos w]
    exact k.2
  · have ex : BaseChangeAndInduction.IsExactAtSplitPlaces h {AutomorphicTensorProduct.cf π two_pos} {AutomorphicTensorProduct.cf π' two_pos} :=
      CMBaseChange.exact_baseChange_of_restriction H T (fun v w m => WeakBaseChangeTransfer.bcw (uc π hπ.1) (uc π' hπ'.1) hR v w m)
    exact BaseChangeAndInduction.InductionLocalClassLemmas.cl_eq_pull gl he (BaseChangeAndInduction.SupportCharacterSeparation.residueDegree_of_localIso he) π π' two_pos ex
end QuaternionJacquetLanglands
end
end
