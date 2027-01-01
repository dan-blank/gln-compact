import ArtinConjecture.GaloisFields.Statements.CuspidalCohomology.DeRhamHypotheses
import ArtinConjecture.GaloisFields.AutomorphicForms.IsobaricEigensystems.DoubleCosetSum
import ArtinConjecture.GaloisFields.AutomorphicForms.IsobaricEigensystems.SatakeCardinality
import ArtinConjecture.GaloisFields.AutomorphicForms.TotallyComplexCohomology.ParameterInduction
import ArtinConjecture.GaloisFields.Families.CohomologyFiniteness.StabilizerResolutionOpenLevel
import Reciprocity.RegularWeight.HomologicalAlgebra.FiniteType.ChainComplexComparison
import Reciprocity.RegularWeight.AutomorphicForms.DeRhamCohomology.Defs
import Functoriality.SmallRank.Assembly.CuspForms.FunctionsAndRepresentations
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false
open scoped NumberField Matrix Classical
open NumberField Filter
open ArithmeticGroupCohomology (localToAdelicGL localComponentGL prodGL dbl)
open AutomorphicCohomology (TS principalLevel₂ IsSph ActsAsSphericalHeckeOperator heckeEigensystemOfHom)
noncomputable section
namespace ArtinGaloisProofs.WeightConventionPairing
open ArtinGalois.Fam ArtinGalois.CohomologicalHeckeSystems ArtinGalois.CuspidalCohomologyInputs


theorem exists_card_eq_and_satake_of_isobaric {E : CharactersWithLocalConditions.Fld} [NumberField E] [IsTotallyComplex E] (B : AutomorphicTensorProduct.Isob E) :
    ∃ S : RamanujanSelberg.RealIsobaricSum E, S.r = Multiset.card B ∧ ∀ v, AutomorphicTensorProduct.SphI B v → S.HasIsobaricSatakeParameters v (AutomorphicTensorProduct.satI B v) := by
  have hx : ∀ π : AutomorphicTensorProduct.CF E, ∃ x : ℝ, (π.f.twAbs x).Unitary := fun π => by
    haveI : Nonempty (Fin π.rk) := ⟨⟨0, π.2⟩⟩
    exact AutomorphicRepresentationsGL.Cusp.exists_unitary π.f
  choose x hx using hx
  let R : RamanujanSelberg.IsobaricMultiset E := B.map fun π => ((⟨⟨π.rk, π.f.twAbs (x π)⟩, π.2, hx π⟩ : AutomorphicRepresentationsGL.UC E), -x π)
  choose F hFn hFs hFi using RamanujanSelberg.up E
  refine ⟨⟨R.toList.length, fun i => F R.toList[i.1].1, fun i => R.toList[i.1].2⟩,
    by simp [R], fun v hv => ?_⟩
  have h2 : RamanujanSelberg.HasIsobaricSatake R v (AutomorphicTensorProduct.satI B v) := by
    refine ⟨fun p hp => ?_, ?_⟩
    · obtain ⟨π, hπ, rfl⟩ := Multiset.mem_map.1 hp
      exact AutomorphicTensorProduct.Sl.sph_abs _ (hv π hπ)
    · rw [AutomorphicTensorProduct.satI, Multiset.bind_map]
      refine Multiset.bind_congr fun π hπ => ?_
      have e := BaseChangeAndInduction.SupportCharacterSeparation.sat_abs BaseChangeAndInduction.Main.glob π.f π.2 (x π : ℂ) (hv π hπ) (AutomorphicTensorProduct.Sl.sph_abs _ (hv π hπ))
      show AutomorphicTensorProduct.sat (π.f.loc v) = (AutomorphicTensorProduct.sat ((π.f.twAbs (x π)).loc v)).map _
      rw [e, Multiset.map_map]
      conv_lhs => rw [← Multiset.map_id (AutomorphicTensorProduct.sat (π.f.loc v))]
      refine Multiset.map_congr rfl fun z _ => ?_
      have q0 : (0 : ℝ) < SymplecticTransfer.qv v := SymplecticTransfer.residueCard_pos₃ v
      show z = z * (SymplecticTransfer.qv v : ℂ) ^ (-(x π : ℂ)) * (((SymplecticTransfer.qv v : ℝ) ^ (- -x π) : ℝ) : ℂ)
      rw [neg_neg, Complex.ofReal_cpow q0.le, mul_assoc,
        ← Complex.cpow_add _ _ (by exact_mod_cast q0.ne'), neg_add_cancel, Complex.cpow_zero, mul_one]
  obtain ⟨h1, h2⟩ := h2
  refine ⟨fun i => RamanujanSelberg.sat R.toList[i.1].1 v,
    fun i => hFs _ v (h1 _ (Multiset.mem_toList.1 (List.getElem_mem _))), ?_⟩
  rw [h2]
  exact RamanujanSelberg.FunctionRepresentationPassage.bind_sum R _

theorem loc_sat {E : CharactersWithLocalConditions.Fld} [NumberField E] [IsTotallyComplex E] {N : ℕ} (hN : 0 < N) {L : ArithmeticGroupCohomology.Level ℂ (ArithmeticGroupCohomology.GLa E N)}
    {S : Finset (RamanujanSelberg.Pl E)} {T : Type} [CommRing T] [Algebra ℂ T] (a : L.Act T) (θ : T →ₐ[ℂ] ℂ) (s : RamanujanSelberg.Pl E → ℕ → T)
    (hL : ArtinGalois.RCt.IsLevelOutsideGL L S) (hs : ∀ v ∉ S, ∀ j ∈ Finset.Icc 1 N, ArtinGalois.RCt.IsSphericalHeckeOperatorGL a v j (s v j)) {Pi : AutomorphicRepresentationsGL.Cusp E (Fin N)}
    {wt : (E →+* ℂ) → Fin N → ℤ} (hw : Pi.Wt wt) (hloc : ArtinGalois.RCt.LocEig a θ Pi) :
    ∀ v ∉ S, AutomorphicTensorProduct.SphI ({AutomorphicTensorProduct.cf Pi hN} : AutomorphicTensorProduct.Isob E) v ∧
      ∀ k ∈ Finset.Icc 1 N, θ (s v k) = UnitaryTraceFormula.ev v N k (AutomorphicTensorProduct.satI ({AutomorphicTensorProduct.cf Pi hN} : AutomorphicTensorProduct.Isob E) v) := by
  intro v hv
  obtain ⟨y, y0, hfix, heig⟩ := hloc v
  obtain ⟨J, -, hK, hJ⟩ := hL.prod
  obtain ⟨J', -, hJ', hχ⟩ := hL.ker
  have hy : ∀ k ∈ SymplecticTransfer.IntegralGLSubgroup v (Fin N), (Pi.loc v).π k y = y := by
    intro k hk
    have m1 : localToAdelicGL v k ∈ L.K := by
      rw [hK]; exact AutomorphicCohomology.DoubleCosetOrbitIsotypic.loc_mem J (by rw [hJ v hv]; exact hk)
    have m2 : localToAdelicGL v k ∈ prodGL J' := AutomorphicCohomology.DoubleCosetOrbitIsotypic.loc_mem J' (by rw [hJ' v hv]; exact hk)
    rw [hfix k m1, hχ ⟨_, m1⟩ m2]
    simp
  have good : (Pi.loc v).Good := (LocalHarmonicAnalysis.locAll.1 E N Pi v).1.1
  have sph : (Pi.loc v).Sph := ⟨y, y0, hy⟩
  refine ⟨?_, fun k hk => ?_⟩
  · intro π hπ
    rw [Multiset.mem_singleton] at hπ
    subst hπ
    exact sph
  have hf : (UnitaryTraceComparison.dc (SymplecticTransfer.IntegralGLSubgroup v (Fin N)) (UnitaryTraceFormula.tk v N k)).Finite := (UnitaryTraceFormula.hL0 UnitaryTraceFormula.os0 E v N (UnitaryTraceFormula.tk v N k)).1
  have e1 := heig (s v k) (ArithmeticGroupCohomology.dbl ℂ (MonoidHom.id _) (SymplecticTransfer.IntegralGLSubgroup v (Fin N)) (UnitaryTraceFormula.tk v N k))
    (by rw [← AutomorphicCohomology.DoubleCosetOrbitIsotypic.dbl_map _ _ _ hf]; exact hs v hv k hk)
  rw [AutomorphicCohomology.DoubleCosetOrbitIsotypic.act_dbl _ _ _ hf] at e1
  have Lc := (UnitaryTraceFormula.localTraceProperties_holds UnitaryTraceFormula.os0 UnitaryTraceFormula.hL0 E N v hN (Pi.loc v) good).2.2.2.2.2.2.2 sph
  have e2 := Lc.2.2.2.2.1 y ((Representation.mem_invariants _ _).2 fun u => hy u u.2) k (Finset.mem_Icc.1 hk).2
  have e3 : AutomorphicTensorProduct.satI {AutomorphicTensorProduct.cf Pi hN} v = AutomorphicTensorProduct.sat (Pi.loc v) := by simp [AutomorphicTensorProduct.satI]
  rw [e3]
  exact smul_left_injective ℂ y0 (e1.symm.trans e2)

variable {B : Base} (D : Datum B)

end ArtinGaloisProofs.WeightConventionPairing
