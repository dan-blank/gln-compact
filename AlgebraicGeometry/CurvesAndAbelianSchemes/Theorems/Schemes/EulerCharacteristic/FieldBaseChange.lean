import AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.GoodReductionJacobian.RelativeGroupLawTranslation
import AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.AbelianSchemes.PolarisationRosati
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.CechCohomology.FinrankIsoPullback
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.CechCohomology.EquivOfIso
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.CohomologyBaseChange.CechBaseChangeEquiv
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.EulerCharacteristic.VanishingAboveCoverSize
namespace FermatProofs.S_AlgebraicGeometry_OModulePresheaf_eulerChar_pullback_eq_eulerChar_of_isPullback_of_field


p2m_open "CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry NeronModelInfra GoodReductionJacobian AlgebraicGeometry.Polarisation"

open scoped TensorProduct

theorem solution
    (K K' : Type) [Field K] [Field K'] [Algebra K K']
    {A A' : Scheme.{0}} (f : A ⟶ Spec (CommRingCat.of K)) [IsProper f] (f' : A' ⟶ Spec (CommRingCat.of K'))
    (g : A' ⟶ A) (hg : IsPullback g f' f (Spec.map (CommRingCat.ofHom (algebraMap K K'))))
    (M : A.Modules) (hM : Scheme.Modules.IsInvertible M)
    (𝒦 : A.OrderedAffineCover) (𝒦' : A'.OrderedAffineCover) :
    (OModulePresheaf.ofModules f' ((Scheme.Modules.pullback g).obj M)).eulerChar 𝒦' =
      (OModulePresheaf.ofModules f M).eulerChar 𝒦 := by

  let p := pullback.fst f (Scheme.TwoAffineOpenCover.specMap K K')
  let q := pullback.snd f (Scheme.TwoAffineOpenCover.specMap K K')
  let Φ : A' ⟶ pullback f (Scheme.TwoAffineOpenCover.specMap K K') := hg.isoPullback.hom
  have hΦp : Φ ≫ p = g := hg.isoPullback_hom_fst
  have hΦq : Φ ≫ q = f' := hg.isoPullback_hom_snd
  have hN : Scheme.Modules.IsInvertible ((Scheme.Modules.pullback p).obj M) := hM.pullback p

  have e : (Scheme.Modules.pullback Φ).obj ((Scheme.Modules.pullback p).obj M) ≅
      (Scheme.Modules.pullback g).obj M :=
    (Scheme.Modules.pullbackComp Φ p).app M ≪≫ (Scheme.Modules.pullbackCongr hΦp).app M

  have hdeg : ∀ n : ℕ,
      (OModulePresheaf.ofModules f' ((Scheme.Modules.pullback g).obj M)).cechFinrank 𝒦' n =
        (OModulePresheaf.ofModules f M).cechFinrank 𝒦 n := by
    intro n

    have h1 := OModulePresheaf.cechFinrank_ofModules_pullback_eq_of_isIso q Φ
      ((Scheme.Modules.pullback p).obj M) hN 𝒦' (𝒦.baseChange f K') n
    have h2 : (OModulePresheaf.ofModules (Φ ≫ q)
          ((Scheme.Modules.pullback Φ).obj ((Scheme.Modules.pullback p).obj M))).cechFinrank 𝒦' n =
        (OModulePresheaf.ofModules (Φ ≫ q) ((Scheme.Modules.pullback g).obj M)).cechFinrank 𝒦' n := by
      obtain ⟨⟨e0⟩, eS, -⟩ := OModulePresheaf.nonempty_cechEquiv_ofModules_of_iso (Φ ≫ q) e 𝒦'
      cases n with
      | zero => simp only [OModulePresheaf.cechFinrank_zero]; exact e0.finrank_eq
      | succ i => obtain ⟨ei⟩ := eS i; simp only [OModulePresheaf.cechFinrank_succ]; exact ei.finrank_eq
    rw [← hΦq, ← h2, h1]

    obtain ⟨-, hflat⟩ := OModulePresheaf.nonempty_cech_baseChange_equiv_of_locallyTrivial f 𝒦 M
      hM.exists_trivialization K'
    obtain ⟨⟨E0⟩, ES⟩ := hflat inferInstance
    cases n with
    | zero =>
      rw [OModulePresheaf.cechFinrank_zero, OModulePresheaf.cechFinrank_zero, E0.finrank_eq,
        Module.finrank_baseChange]
    | succ i =>
      obtain ⟨Ei⟩ := ES i
      rw [OModulePresheaf.cechFinrank_succ, OModulePresheaf.cechFinrank_succ, Ei.finrank_eq,
        Module.finrank_baseChange]

  obtain ⟨-, -, -, hK⟩ := OModulePresheaf.subsingleton_HSucc_and_eulerChar_eq_sum_range_of_card_le
    (OModulePresheaf.ofModules f M) 𝒦
  obtain ⟨-, -, -, hK'⟩ := OModulePresheaf.subsingleton_HSucc_and_eulerChar_eq_sum_range_of_card_le
    (OModulePresheaf.ofModules f' ((Scheme.Modules.pullback g).obj M)) 𝒦'
  rw [(hK' inferInstance).2 (max (Fintype.card 𝒦.ι) (Fintype.card 𝒦'.ι)) (le_max_right _ _),
    (hK inferInstance).2 (max (Fintype.card 𝒦.ι) (Fintype.card 𝒦'.ι)) (le_max_left _ _)]
  exact Finset.sum_congr rfl fun i _ => by rw [hdeg i]
end S_AlgebraicGeometry_OModulePresheaf_eulerChar_pullback_eq_eulerChar_of_isPullback_of_field
end FermatProofs
section


open CategoryTheory CategoryTheory.Limits MonoidalCategory AlgebraicGeometry NeronModelInfra GoodReductionJacobian AlgebraicGeometry.Polarisation

theorem AlgebraicGeometry.OModulePresheaf.eulerChar_pullback_eq_eulerChar_of_isPullback_of_field
    (K K' : Type) [Field K] [Field K'] [Algebra K K']
    {A A' : Scheme.{0}} (f : A ⟶ Spec (CommRingCat.of K)) [IsProper f] (f' : A' ⟶ Spec (CommRingCat.of K'))
    (g : A' ⟶ A) (hg : IsPullback g f' f (Spec.map (CommRingCat.ofHom (algebraMap K K'))))
    (M : A.Modules) (hM : Scheme.Modules.IsInvertible M)
    (𝒦 : A.OrderedAffineCover) (𝒦' : A'.OrderedAffineCover) :
    (OModulePresheaf.ofModules f' ((Scheme.Modules.pullback g).obj M)).eulerChar 𝒦' =
      (OModulePresheaf.ofModules f M).eulerChar 𝒦 := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_OModulePresheaf_eulerChar_pullback_eq_eulerChar_of_isPullback_of_field.solution
end
