import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.Rigidity.JacobianProperIntegralCommutative
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.RelativeGroupLaw.JacobianRelativeDimensionOverField
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.PolarisationKernel.TrivialPullbackFst
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.PolarisationKernel.IdentityRepresentsStabilizer
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.RiemannRoch.JacobianEulerCharacteristicSquareStabilizerRank
namespace FermatProofs.S_GoodReductionJacobian_AbelianSchemePropertyBundle_eulerChar_sq_eq_one_of_kernelTrivial


p2m_open "CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry NeronModelInfra GoodReductionJacobian AlgebraicGeometry.Polarisation"

theorem solution
    (K : Type) [Field K] {A : Scheme.{0}} (f : A ⟶ Spec (CommRingCat.of K)) (L : RelativeGroupLaw K f)
    (hA : AbelianSchemePropertyBundle K f) (𝒦 : A.OrderedAffineCover)
    (𝓛 : A.Modules) (h𝓛 : Scheme.Modules.IsInvertible 𝓛) (hK : KernelTrivial f L 𝓛) :
    ((OModulePresheaf.ofModules f 𝓛).eulerChar 𝒦) ^ 2 = 1 := by

  let Kb : Type := AlgebraicClosure K
  let ι : Spec (CommRingCat.of Kb) ⟶ Spec (CommRingCat.of K) := Spec.map (CommRingCat.ofHom (algebraMap K Kb))
  let f' := pullback.snd f ι
  let g := pullback.fst f ι
  let L' : RelativeGroupLaw Kb f' := L.baseChange ι
  have hA' : AbelianSchemePropertyBundle Kb f' := hA.baseChange_of_field ι
  have : IsProper f := hA.proper
  have : Smooth f' := hA'.smooth
  have : IsProper f' := hA'.proper
  have : GeometricallyIntegral f' := hA'.geometricallyIntegral
  have hc' : L'.IsCommutative := RelativeGroupLaw.isCommutative_of_isProper_of_geometricallyIntegral L'
  obtain ⟨d, hd⟩ := RelativeGroupLaw.exists_smoothOfRelativeDimension_of_smooth L'
  have := hd

  have hL' : ∀ (T : Scheme.{0}) (t' : T ⟶ Spec (CommRingCat.of Kb)) (P Q : SchemeHomOver t' f'),
      (L'.mul t' P Q).1 ≫ pullback.fst f ι =
        (L.mul (t' ≫ ι) ⟨P.1 ≫ pullback.fst f ι, by rw [Category.assoc, pullback.condition, ← Category.assoc, P.2]⟩
          ⟨Q.1 ≫ pullback.fst f ι, by rw [Category.assoc, pullback.condition, ← Category.assoc, Q.2]⟩).1 := by
    intro T t' P Q
    show (RelativeGroupLaw.baseChangePointOfBase ι _).1 ≫ _ = _
    rw [RelativeGroupLaw.baseChangePointOfBase_coe, pullback.lift_fst]
    rfl
  have hKT' : KernelTrivial f' L' ((Scheme.Modules.pullback g).obj 𝓛) :=
    kernelTrivial_pullback_fst_of_kernelTrivial f L 𝓛 h𝓛 hK Kb L' hL'
  have h𝓛' : Scheme.Modules.IsInvertible ((Scheme.Modules.pullback g).obj 𝓛) := Scheme.Modules.IsInvertible.pullback g h𝓛

  obtain ⟨hci, hfin, hrank, hrep⟩ :=
    isClosedImmersion_one_and_forall_iff_isInStabilizer_of_kernelTrivial Kb f' L' hA' _ h𝓛' hKT'

  have : CompactSpace ↑(pullback f ι) := QuasiCompact.compactSpace_of_compactSpace f'
  obtain ⟨𝒦'⟩ := Scheme.nonempty_orderedAffineCover_of_compactSpace (pullback f ι)
  have hcount := AbelianSchemePropertyBundle.eulerChar_sq_eq_finrank_of_isInStabilizer_iff_universe_zero
    Kb f' L' hc' hA' d 𝒦' _ h𝓛' (L'.one (𝟙 _)).1 hci hfin hrep

  have hχ := OModulePresheaf.eulerChar_pullback_eq_eulerChar_of_isPullback_of_field K Kb f f' g
    (IsPullback.of_hasPullback f ι) 𝓛 h𝓛 𝒦 𝒦'
  rw [← hχ, hcount]
  exact_mod_cast hrank
end S_GoodReductionJacobian_AbelianSchemePropertyBundle_eulerChar_sq_eq_one_of_kernelTrivial
end FermatProofs
section


open CategoryTheory CategoryTheory.Limits MonoidalCategory AlgebraicGeometry NeronModelInfra GoodReductionJacobian AlgebraicGeometry.Polarisation

theorem GoodReductionJacobian.AbelianSchemePropertyBundle.eulerChar_sq_eq_one_of_kernelTrivial
    (K : Type) [Field K] {A : Scheme.{0}} (f : A ⟶ Spec (CommRingCat.of K)) (L : RelativeGroupLaw K f)
    (hA : AbelianSchemePropertyBundle K f) (𝒦 : A.OrderedAffineCover)
    (𝓛 : A.Modules) (h𝓛 : Scheme.Modules.IsInvertible 𝓛) (hK : KernelTrivial f L 𝓛) :
    ((OModulePresheaf.ofModules f 𝓛).eulerChar 𝒦) ^ 2 = 1 := by p2m_exact_reverting @_root_.FermatProofs.S_GoodReductionJacobian_AbelianSchemePropertyBundle_eulerChar_sq_eq_one_of_kernelTrivial.solution
end
