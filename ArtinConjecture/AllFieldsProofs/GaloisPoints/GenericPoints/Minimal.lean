import ArtinConjecture.AllFieldsProofs.GaloisPoints.GenericPoints.Torus
import ArtinConjecture.AllFields.GaloisPoints.DimensionByDerivations
import ArtinConjecture.AllFields.BaseChange.Main.InitialPoints
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.YSeeds
open ArtinAllFields ArtinAllFields.Gal ArtinSoluble ArtinSoluble.CA IsLocalRing Module
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {n : ℕ} {b : Frame F} {S : F.Lev}

theorem isCompleteNoetherianLocal_iwasawa₃ (G : Type) [CommGroup G] [TopologicalSpace G] [IsFiniteZpModule p G] : IsCNL (Iwasawa ℤ_[p] G) :=
  have : IsCNL ℤ_[p] := {}
  {}

theorem resFin_iwasawa (G : Type) [CommGroup G] [TopologicalSpace G] [IsFiniteZpModule p G] : ResFin p (Iwasawa ℤ_[p] G) := by
  have hs : Function.Surjective (Iwasawa.aug ℤ_[p] G) := fun a => ⟨algebraMap ℤ_[p] _ a, by simp⟩
  let g := (residue ℤ_[p]).comp (Iwasawa.aug ℤ_[p] G).toRingHom
  have gs : Function.Surjective g := Ideal.Quotient.mk_surjective.comp hs
  have e : RingHom.ker g = maximalIdeal (Iwasawa ℤ_[p] G) :=
    eq_maximalIdeal (RingHom.ker_isMaximal_of_surjective g gs)
  have : Finite (ResidueField ℤ_[p]) := .of_equiv _ PadicInt.residueField.symm.toEquiv
  refine ⟨?_, fun u => (?_ : ¬ IsUnit (p : ℤ_[p])) (by simpa using u.map (Iwasawa.aug ℤ_[p] G))⟩
  · rw [ringJacobson_eq_maximalIdeal, ← e]
    exact Finite.of_equiv _ (RingHom.quotientKerEquivOfSurjective gs).symm.toEquiv
  · simp [PadicInt.isUnit_iff, (Fact.out : p.Prime).one_lt.ne']

theorem isSeedPt_torus (ok : Ok n b S) {z : Point (Y n b S)} (hz : z.IsSeed) :
    S.IsSeedPt (z.specialFibrePrime.comap (Y0.torus n b S)) ∧ S.ratios (z.specialFibrePrime.comap (Y0.torus n b S)) = z.characterRatioPrimes := by
  have loc := isLocPt_universalPoint n b S
  have lY : IsLocalHom (Ideal.Quotient.mk (I0 n b S)) := .of_surjective _ Ideal.Quotient.mk_surjective
  have loc0 := loc.map (Ideal.Quotient.mk (I0 n b S))
  have hU := BaseChange₃.hypU_of_full ok.full
  have has := (IsLocPt.toTorus_sum loc0 ok.deep (padicIntHom p (Y0 n b S)) (Y0.t_eq n b S) (Y0.chars n b S) fun i g => Y0.coe_chars n b S i g).1
  have h1 (i g) : (Y0.chars n b S i g : Y0 n b S) - 1 ∈ maximalIdeal (Y0 n b S) := by
    rw [← residue_eq_zero_iff, map_sub, map_one, sub_eq_zero]; exact residue_chars loc0 i g
  obtain ⟨e, hiu⟩ := Fld.Lev.ratios_sum hU (padicIntHom p (Y0 n b S)) has h1 z.specialFibrePrime
  have e0 : RingHom.ker (Ideal.Quotient.lift _ z.f hz.le) = z.specialFibrePrime := Ideal.ker_quotient_lift _ hz.le
  have pr : z.specialFibrePrime.IsPrime := e0 ▸ RingHom.ker_isPrime _
  refine ⟨⟨Ideal.IsPrime.comap _, ?_, ?_⟩, e⟩
  · refine sup_le ((Ideal.span_singleton_le_iff_mem _).2 ?_) (iSup_le fun i => (hiu i).trans ?_)
    · rw [Ideal.mem_comap, map_natCast, Y0.p_eq]; exact zero_mem _
    · exact fun a ha => by rw [Ideal.mem_comap, show Y0.torus n b S a = 0 from ha]; exact zero_mem _
  · rw [show S.ratios (z.specialFibrePrime.comap (Y0.torus n b S)) = z.characterRatioPrimes from e]; exact hz.seed

end ArtinAllFieldsProofs.YSeeds
