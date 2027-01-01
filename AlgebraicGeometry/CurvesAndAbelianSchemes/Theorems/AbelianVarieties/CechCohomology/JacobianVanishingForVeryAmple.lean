import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.AbelianSchemes.JacobianPullbackToField
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.Polarisation.VeryAmpleVanishing
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.CohomologyBaseChange.VanishingDescendsFieldExtension
namespace FermatProofs.S_GoodReductionJacobian_AbelianSchemePropertyBundle_exists_relativeGroupLaw_pullbackSnd_specMap_and_closedImmersionBySections


open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian

namespace H2FieldBC

theorem main
    {S : Type} [CommRing S] {A : Scheme} {f : A ⟶ Spec (CommRingCat.of S)}
    (L : RelativeGroupLaw S f) (hA : AbelianSchemePropertyBundle S f)
    (𝓛 : A.Modules) (hinv : Scheme.Modules.IsInvertible 𝓛) (hva : Scheme.Modules.ClosedImmersionBySections 𝓛 f)
    (K : Type) [Field K] [Algebra S K] :
    ∃ L' : RelativeGroupLaw K (Limits.pullback.snd f (Scheme.TwoAffineOpenCover.specMap S K)),
      AbelianSchemePropertyBundle K (Limits.pullback.snd f (Scheme.TwoAffineOpenCover.specMap S K)) ∧
      Scheme.Modules.IsInvertible
        ((Scheme.Modules.pullback (Limits.pullback.fst f (Scheme.TwoAffineOpenCover.specMap S K))).obj 𝓛) ∧
      Scheme.Modules.ClosedImmersionBySections
        ((Scheme.Modules.pullback (Limits.pullback.fst f (Scheme.TwoAffineOpenCover.specMap S K))).obj 𝓛)
        (Limits.pullback.snd f (Scheme.TwoAffineOpenCover.specMap S K)) := by
  have sq : IsPullback (Limits.pullback.fst f (Scheme.TwoAffineOpenCover.specMap S K))
      (Limits.pullback.snd f (Scheme.TwoAffineOpenCover.specMap S K)) f (Spec.map (CommRingCat.ofHom (algebraMap S K))) :=
    IsPullback.of_hasPullback f (Scheme.TwoAffineOpenCover.specMap S K)
  refine ⟨L.baseChange (Scheme.TwoAffineOpenCover.specMap S K), ?_, Scheme.Modules.IsInvertible.pullback _ hinv, ?_⟩
  · exact GoodReductionJacobian.AbelianSchemePropertyBundle.of_isPullback_of_field hA K (algebraMap S K) _ _ sq
      (L.baseChange (Scheme.TwoAffineOpenCover.specMap S K))
  · obtain ⟨N, 𝔓, hci⟩ := hva
    obtain ⟨𝔓', -, -, sq'⟩ :=
      AlgebraicGeometry.Scheme.Modules.ProjPresentation.exists_baseChange_of_isPullback (R := S) (A := K) sq 𝔓
    exact ⟨N, 𝔓', MorphismProperty.of_isPullback (P := @IsClosedImmersion) sq' hci⟩

end H2FieldBC

theorem solution
    {S : Type} [CommRing S] {A : Scheme} {f : A ⟶ Spec (CommRingCat.of S)}
    (L : RelativeGroupLaw S f) (hA : AbelianSchemePropertyBundle S f)
    (𝓛 : A.Modules) (hinv : Scheme.Modules.IsInvertible 𝓛) (hva : Scheme.Modules.ClosedImmersionBySections 𝓛 f)
    (K : Type) [Field K] [Algebra S K] :
    ∃ L' : RelativeGroupLaw K (Limits.pullback.snd f (Scheme.TwoAffineOpenCover.specMap S K)),
      AbelianSchemePropertyBundle K (Limits.pullback.snd f (Scheme.TwoAffineOpenCover.specMap S K)) ∧
      Scheme.Modules.IsInvertible
        ((Scheme.Modules.pullback (Limits.pullback.fst f (Scheme.TwoAffineOpenCover.specMap S K))).obj 𝓛) ∧
      Scheme.Modules.ClosedImmersionBySections
        ((Scheme.Modules.pullback (Limits.pullback.fst f (Scheme.TwoAffineOpenCover.specMap S K))).obj 𝓛)
        (Limits.pullback.snd f (Scheme.TwoAffineOpenCover.specMap S K)) :=
  H2FieldBC.main L hA 𝓛 hinv hva K
end S_GoodReductionJacobian_AbelianSchemePropertyBundle_exists_relativeGroupLaw_pullbackSnd_specMap_and_closedImmersionBySections
end FermatProofs
section


open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian

theorem GoodReductionJacobian.AbelianSchemePropertyBundle.exists_relativeGroupLaw_pullbackSnd_specMap_and_closedImmersionBySections
    {S : Type} [CommRing S] {A : Scheme} {f : A ⟶ Spec (CommRingCat.of S)}
    (L : RelativeGroupLaw S f) (hA : AbelianSchemePropertyBundle S f)
    (𝓛 : A.Modules) (hinv : Scheme.Modules.IsInvertible 𝓛) (hva : Scheme.Modules.ClosedImmersionBySections 𝓛 f)
    (K : Type) [Field K] [Algebra S K] :
    ∃ L' : RelativeGroupLaw K (Limits.pullback.snd f (Scheme.TwoAffineOpenCover.specMap S K)),
      AbelianSchemePropertyBundle K (Limits.pullback.snd f (Scheme.TwoAffineOpenCover.specMap S K)) ∧
      Scheme.Modules.IsInvertible
        ((Scheme.Modules.pullback (Limits.pullback.fst f (Scheme.TwoAffineOpenCover.specMap S K))).obj 𝓛) ∧
      Scheme.Modules.ClosedImmersionBySections
        ((Scheme.Modules.pullback (Limits.pullback.fst f (Scheme.TwoAffineOpenCover.specMap S K))).obj 𝓛)
        (Limits.pullback.snd f (Scheme.TwoAffineOpenCover.specMap S K)) := by p2m_exact_reverting @_root_.FermatProofs.S_GoodReductionJacobian_AbelianSchemePropertyBundle_exists_relativeGroupLaw_pullbackSnd_specMap_and_closedImmersionBySections.solution
end
namespace FermatProofs.S_GoodReductionJacobian_AbelianSchemePropertyBundle_exists_forall_subsingleton_HSucc_pullback_fst_of_closedImmersionBySections


open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian

theorem solution
    {S : Type} [CommRing S] {A : Scheme} {f : A ⟶ Spec (CommRingCat.of S)}
    (L : RelativeGroupLaw S f) (hA : AbelianSchemePropertyBundle S f)
    (𝓛 : A.Modules) (hinv : Scheme.Modules.IsInvertible 𝓛) (hva : Scheme.Modules.ClosedImmersionBySections 𝓛 f)
    (K : Type) [Field K] [Algebra S K] :
    ∃ 𝒲 : (Limits.pullback f (Scheme.TwoAffineOpenCover.specMap S K)).OrderedAffineCover, ∀ i : ℕ,
      Subsingleton ((OModulePresheaf.ofModules (Limits.pullback.snd f (Scheme.TwoAffineOpenCover.specMap S K))
        ((Scheme.Modules.pullback (Limits.pullback.fst f (Scheme.TwoAffineOpenCover.specMap S K))).obj 𝓛)).HSucc 𝒲 i) := by
  obtain ⟨LK, hAK, hinvK, hvaK⟩ :=
    GoodReductionJacobian.AbelianSchemePropertyBundle.exists_relativeGroupLaw_pullbackSnd_specMap_and_closedImmersionBySections
      L hA 𝓛 hinv hva K
  have : IsProper (Limits.pullback.snd f (Scheme.TwoAffineOpenCover.specMap S K)) := hAK.proper
  have : CompactSpace ↥(Limits.pullback f (Scheme.TwoAffineOpenCover.specMap S K)) :=
    QuasiCompact.compactSpace_of_compactSpace (Limits.pullback.snd f (Scheme.TwoAffineOpenCover.specMap S K))
  obtain ⟨𝒲⟩ := AlgebraicGeometry.Scheme.nonempty_orderedAffineCover_of_compactSpace
    (Limits.pullback f (Scheme.TwoAffineOpenCover.specMap S K))
  refine ⟨𝒲, fun i => ?_⟩
  obtain ⟨LKK, hAKK, hinvKK, hvaKK⟩ :=
    GoodReductionJacobian.AbelianSchemePropertyBundle.exists_relativeGroupLaw_pullbackSnd_specMap_and_closedImmersionBySections
      LK hAK _ hinvK hvaK (AlgebraicClosure K)
  exact AlgebraicGeometry.OModulePresheaf.subsingleton_HSucc_of_forall_subsingleton_HSucc_baseChange_of_field
    (Limits.pullback.snd f (Scheme.TwoAffineOpenCover.specMap S K)) 𝒲 _ (fun x => hinvK.exists_trivialization x)
    (AlgebraicClosure K)
    (fun j =>
      AlgebraicGeometry.Polarisation.subsingleton_HSucc_of_closedImmersionBySections_of_isAlgClosed
        (AlgebraicClosure K) _ LKK hAKK _ hinvKK hvaKK (𝒲.baseChange _ (AlgebraicClosure K)) j)
    i
end S_GoodReductionJacobian_AbelianSchemePropertyBundle_exists_forall_subsingleton_HSucc_pullback_fst_of_closedImmersionBySections
end FermatProofs
section


open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian

theorem GoodReductionJacobian.AbelianSchemePropertyBundle.exists_forall_subsingleton_HSucc_pullback_fst_of_closedImmersionBySections
    {S : Type} [CommRing S] {A : Scheme} {f : A ⟶ Spec (CommRingCat.of S)}
    (L : RelativeGroupLaw S f) (hA : AbelianSchemePropertyBundle S f)
    (𝓛 : A.Modules) (hinv : Scheme.Modules.IsInvertible 𝓛) (hva : Scheme.Modules.ClosedImmersionBySections 𝓛 f)
    (K : Type) [Field K] [Algebra S K] :
    ∃ 𝒲 : (Limits.pullback f (Scheme.TwoAffineOpenCover.specMap S K)).OrderedAffineCover, ∀ i : ℕ,
      Subsingleton ((OModulePresheaf.ofModules (Limits.pullback.snd f (Scheme.TwoAffineOpenCover.specMap S K))
        ((Scheme.Modules.pullback (Limits.pullback.fst f (Scheme.TwoAffineOpenCover.specMap S K))).obj 𝓛)).HSucc 𝒲 i) := by p2m_exact_reverting @_root_.FermatProofs.S_GoodReductionJacobian_AbelianSchemePropertyBundle_exists_forall_subsingleton_HSucc_pullback_fst_of_closedImmersionBySections.solution
end
