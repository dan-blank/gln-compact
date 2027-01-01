import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.Rigidity.JacobianProperIntegralCommutative
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.RelativeGroupLaw.JacobianRelativeDimensionOverField
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.RiemannRoch.JacobianEulerCharacteristicSquareStabilizerRank
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.LineBundles.JacobianStabilizerFiniteOfEulerCharacteristic
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.PolarisationKernel.TrivialOfStabilizerIso
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.PolarisationKernel.TrivialDescendsFieldExtension
namespace FermatProofs.S_AlgebraicGeometry_isIso_of_isFinite_of_finrank_closedPoint_eq_one


open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

theorem solution
    (K : Type) [Field K] {Z : Scheme.{0}} (p : Z ⟶ Spec (CommRingCat.of K)) [IsFinite p]
    (h : p.finrank (IsLocalRing.closedPoint K) = 1) :
    IsIso p := by
  refine (Scheme.Hom.isIso_iff_finrank_eq p).mpr ?_
  funext s
  have hs : s = IsLocalRing.closedPoint K := by
    apply PrimeSpectrum.ext
    rw [Ideal.eq_bot_of_prime s.asIdeal]
    exact (Ideal.eq_bot_of_prime _).symm
  rw [hs, h]
  rfl
end S_AlgebraicGeometry_isIso_of_isFinite_of_finrank_closedPoint_eq_one
end FermatProofs
section


open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

theorem AlgebraicGeometry.isIso_of_isFinite_of_finrank_closedPoint_eq_one
    (K : Type) [Field K] {Z : Scheme.{0}} (p : Z ⟶ Spec (CommRingCat.of K)) [IsFinite p]
    (h : p.finrank (IsLocalRing.closedPoint K) = 1) :
    IsIso p := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_isIso_of_isFinite_of_finrank_closedPoint_eq_one.solution
end
namespace FermatProofs.S_GoodReductionJacobian_AbelianSchemePropertyBundle_kernelTrivial_of_eulerChar_sq_eq_one


p2m_open "CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry NeronModelInfra GoodReductionJacobian AlgebraicGeometry.Polarisation"

theorem solution
    (k : Type) [Field k] {A : Scheme.{0}} (f : A ⟶ Spec (CommRingCat.of k)) (L : RelativeGroupLaw k f)
    (hA : AbelianSchemePropertyBundle k f) (𝒦 : A.OrderedAffineCover)
    (𝓛 : A.Modules) (h𝓛 : Scheme.Modules.IsInvertible 𝓛)
    (hχ : ((OModulePresheaf.ofModules f 𝓛).eulerChar 𝒦) ^ 2 = 1) :
    KernelTrivial f L 𝓛 := by
  let kb : Type := AlgebraicClosure k
  let ι : Spec (CommRingCat.of kb) ⟶ Spec (CommRingCat.of k) := Spec.map (CommRingCat.ofHom (algebraMap k kb))
  let f' := pullback.snd f ι
  let g := pullback.fst f ι
  let L' : RelativeGroupLaw kb f' := L.baseChange ι
  have hA' : AbelianSchemePropertyBundle kb f' := hA.baseChange_of_field ι
  have : IsProper f := hA.proper
  have : Smooth f' := hA'.smooth
  have : IsProper f' := hA'.proper
  have : GeometricallyIntegral f' := hA'.geometricallyIntegral
  have hc' : L'.IsCommutative := RelativeGroupLaw.isCommutative_of_isProper_of_geometricallyIntegral L'
  obtain ⟨d, hd⟩ := RelativeGroupLaw.exists_smoothOfRelativeDimension_of_smooth L'
  have := hd
  have h𝓛' : Scheme.Modules.IsInvertible ((Scheme.Modules.pullback g).obj 𝓛) := Scheme.Modules.IsInvertible.pullback g h𝓛
  have : CompactSpace ↑(pullback f ι) := QuasiCompact.compactSpace_of_compactSpace f'
  obtain ⟨𝒦'⟩ := Scheme.nonempty_orderedAffineCover_of_compactSpace (pullback f ι)

  have hχK := OModulePresheaf.eulerChar_pullback_eq_eulerChar_of_isPullback_of_field k kb f f' g
    (IsPullback.of_hasPullback f ι) 𝓛 h𝓛 𝒦 𝒦'
  have hsq : ((OModulePresheaf.ofModules f' ((Scheme.Modules.pullback g).obj 𝓛)).eulerChar 𝒦') ^ 2 = 1 := by rw [hχK]; exact hχ
  have hne : (OModulePresheaf.ofModules f' ((Scheme.Modules.pullback g).obj 𝓛)).eulerChar 𝒦' ≠ 0 := by
    intro h0; rw [h0] at hsq; norm_num at hsq

  obtain ⟨KL, κ, hci, hfin, hrep⟩ :=
    RelativeGroupLaw.exists_isClosedImmersion_isFinite_forall_iff_isInStabilizer_of_eulerChar_ne_zero kb L' hA' _ h𝓛' 𝒦' hne
  have hcount := AbelianSchemePropertyBundle.eulerChar_sq_eq_finrank_of_isInStabilizer_iff_universe_zero
    kb f' L' hc' hA' d 𝒦' _ h𝓛' κ hci hfin (fun R _ t x => hrep t x)
  have hrank : (κ ≫ f').finrank (IsLocalRing.closedPoint kb) = 1 := by
    have : ((κ ≫ f').finrank (IsLocalRing.closedPoint kb) : ℤ) = 1 := by rw [← hcount, hsq]
    exact_mod_cast this
  have : IsFinite (κ ≫ f') := hfin
  have : IsClosedImmersion κ := hci
  have : IsIso (κ ≫ f') := isIso_of_isFinite_of_finrank_closedPoint_eq_one kb (κ ≫ f') hrank
  have hKT' : KernelTrivial f' L' ((Scheme.Modules.pullback g).obj 𝓛) :=
    kernelTrivial_of_isIso_of_forall_iff_isInStabilizer kb f' L' _ h𝓛' κ (fun t x => hrep t x)

  have hg_mul : ∀ {T : Scheme.{0}} (t' : T ⟶ Spec (CommRingCat.of kb)) (P Q : SchemeHomOver t' f'),
      (L'.mul t' P Q).1 ≫ g =
        (L.mul (t' ≫ Spec.map (CommRingCat.ofHom (algebraMap k kb)))
          ⟨P.1 ≫ g, by rw [Category.assoc, (IsPullback.of_hasPullback f ι).w, ← Category.assoc, P.2]⟩
          ⟨Q.1 ≫ g, by rw [Category.assoc, (IsPullback.of_hasPullback f ι).w, ← Category.assoc, Q.2]⟩).1 := by
    intro T t' P Q
    show (RelativeGroupLaw.baseChangePointOfBase ι _).1 ≫ _ = _
    rw [RelativeGroupLaw.baseChangePointOfBase_coe, pullback.lift_fst]
    rfl
  exact kernelTrivial_of_kernelTrivial_pullback_of_isPullback_of_field k kb f L f' L' g
    (IsPullback.of_hasPullback f ι) hg_mul 𝓛 h𝓛 hKT'
end S_GoodReductionJacobian_AbelianSchemePropertyBundle_kernelTrivial_of_eulerChar_sq_eq_one
end FermatProofs
section


open CategoryTheory CategoryTheory.Limits MonoidalCategory AlgebraicGeometry NeronModelInfra GoodReductionJacobian AlgebraicGeometry.Polarisation

theorem GoodReductionJacobian.AbelianSchemePropertyBundle.kernelTrivial_of_eulerChar_sq_eq_one
    (k : Type) [Field k] {A : Scheme.{0}} (f : A ⟶ Spec (CommRingCat.of k)) (L : RelativeGroupLaw k f)
    (hA : AbelianSchemePropertyBundle k f) (𝒦 : A.OrderedAffineCover)
    (𝓛 : A.Modules) (h𝓛 : Scheme.Modules.IsInvertible 𝓛)
    (hχ : ((OModulePresheaf.ofModules f 𝓛).eulerChar 𝒦) ^ 2 = 1) :
    KernelTrivial f L 𝓛 := by p2m_exact_reverting @_root_.FermatProofs.S_GoodReductionJacobian_AbelianSchemePropertyBundle_kernelTrivial_of_eulerChar_sq_eq_one.solution
end
