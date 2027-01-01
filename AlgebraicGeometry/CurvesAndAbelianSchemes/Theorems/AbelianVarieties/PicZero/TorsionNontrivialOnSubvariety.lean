import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.PicZero.TranslateTensorDual
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.Torsion.JacobianPrimaryTorsionDense
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.RiemannForm.TranslationStabilizerClosed
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.ProjectiveEmbeddings.FinitePullback
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.Polarisation.PicZeroNoSections
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.CoherentCohomology.EulerHilbertPolynomialMonoidal
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.RelativeGroupLaw.JacobianTranslationMul
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.AbelianSchemes.JacobianCommutativity
namespace FermatProofs.S_AlgebraicGeometry_RiemannForm_translation_eq_translate_toUnitPt_and_translate_eq_translation_ofUnitPt


open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian AlgebraicGeometry.RiemannForm

theorem solution
    (k : Type) [Field k] {A : Scheme.{0}} (f : A ⟶ Spec (CommRingCat.of k)) (L : RelativeGroupLaw k f) :
    (∀ x : Pt f, translation f L x = L.translate (toUnitPt f x)) ∧
    (∀ y : SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) f, L.translate y = translation f L (ofUnitPt f y)) := by
  exact ⟨fun _ => rfl, fun _ => rfl⟩
end S_AlgebraicGeometry_RiemannForm_translation_eq_translate_toUnitPt_and_translate_eq_translation_ofUnitPt
end FermatProofs
section


open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian
  AlgebraicGeometry.RiemannForm

theorem AlgebraicGeometry.RiemannForm.translation_eq_translate_toUnitPt_and_translate_eq_translation_ofUnitPt
    (k : Type) [Field k] {A : Scheme.{0}} (f : A ⟶ Spec (CommRingCat.of k)) (L : RelativeGroupLaw k f) :
    (∀ x : Pt f, translation f L x = L.translate (toUnitPt f x)) ∧
    (∀ y : SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) f, L.translate y = translation f L (ofUnitPt f y)) := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_RiemannForm_translation_eq_translate_toUnitPt_and_translate_eq_translation_ofUnitPt.solution
end
namespace FermatProofs.S_AlgebraicGeometry_Polarisation_exists_inPicZero_tensorPow_iso_unit_not_nonempty_pullback_iso_unit_of_isClosedImmersion


p2m_open "CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry NeronModelInfra GoodReductionJacobian AlgebraicGeometry.Polarisation AlgebraicGeometry.RiemannForm GoodReductionJacobian.RelativeGroupLaw.AlgPoints"

universe u

namespace TorsionTwist

attribute [local instance] MvPolynomial.gradedAlgebra

noncomputable def tensorPowMapIso {X : Scheme.{u}} {M M' : X.Modules} (e : M ≅ M') :
    ∀ n : ℕ, M.tensorPow n ≅ M'.tensorPow n
  | 0 => Iso.refl _
  | n + 1 => tensorIso (tensorPowMapIso e n) e

noncomputable def unitTensorPowIso (X : Scheme.{u}) : ∀ n : ℕ, (𝟙_ X.Modules).tensorPow n ≅ 𝟙_ X.Modules
  | 0 => Iso.refl _
  | n + 1 => tensorIso (unitTensorPowIso X n) (Iso.refl _) ≪≫ λ_ _

noncomputable def shuffleIso {X : Scheme.{u}} (A B C D : X.Modules) :
    (A ⊗ B) ⊗ (C ⊗ D) ≅ (A ⊗ C) ⊗ (B ⊗ D) :=
  α_ A B (C ⊗ D) ≪≫ whiskerLeftIso A ((α_ B C D).symm ≪≫ whiskerRightIso (β_ B C) D ≪≫ α_ C B D) ≪≫
    (α_ A C (B ⊗ D)).symm

theorem eulerChar_congr {R : Type u} [CommRing R] {V : Scheme.{u}} (π : V ⟶ Spec (.of R)) {M M' : V.Modules}
    (e : M ≅ M') (K : V.OrderedAffineCover) :
    (OModulePresheaf.ofModules π M).eulerChar K = (OModulePresheaf.ofModules π M').eulerChar K := by
  obtain ⟨⟨e0⟩, hS, -⟩ := OModulePresheaf.nonempty_cechEquiv_ofModules_of_iso π e K
  rw [OModulePresheaf.eulerChar_def, OModulePresheaf.eulerChar_def]
  refine Finset.sum_congr rfl fun n _ => ?_
  cases n with
  | zero => rw [OModulePresheaf.cechFinrank_zero, OModulePresheaf.cechFinrank_zero, e0.finrank_eq]
  | succ i => rw [OModulePresheaf.cechFinrank_succ, OModulePresheaf.cechFinrank_succ, (hS i).some.finrank_eq]

theorem exists_σ_ne_zero {R : Type u} [CommRing R] {X : Scheme.{u}} {M : X.Modules} {f : X ⟶ Spec (.of R)}
    {N : ℕ} (𝔓 : M.ProjPresentation f N) [Nonempty X] : ∃ i, 𝔓.σ i ≠ 0 := by
  obtain ⟨x⟩ := ‹Nonempty X›
  have hcov := Proj.iSup_basicOpen_eq_top (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) R)
    (MvPolynomial.X : Fin (N + 1) → MvPolynomial (Fin (N + 1)) R) (ProjSpace.irrelevant_le_span_X R N)
  have hx : 𝔓.toProj.base x ∈ (⊤ : (Proj (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) R)).Opens) := trivial
  rw [← hcov] at hx
  obtain ⟨i, hi⟩ := TopologicalSpace.Opens.mem_iSup.mp hx
  refine ⟨i, fun h0 => ?_⟩
  let V : X.Opens := 𝔓.toProj ⁻¹ᵁ Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) R) (MvPolynomial.X i)
  have hxV : x ∈ V := hi
  have hbij := 𝔓.frame i V le_rfl
  have hres : M.presheaf.map (homOfLE (le_top : V ≤ ⊤)).op (𝔓.σ i) = 0 := by rw [h0, map_zero]
  have hsub : Subsingleton Γ(X, V) := ⟨fun a b => hbij.1 (by simp only [hres, smul_zero])⟩
  have : Nontrivial Γ(X, V) := (X.presheaf.germ V x hxV).hom.domain_nontrivial
  exact false_of_nontrivial_of_subsingleton Γ(X, V)

theorem nonempty_orderedAffineCover (X : Scheme.{u}) [CompactSpace X] : Nonempty X.OrderedAffineCover := by
  classical
  let 𝒱 := X.affineCover.finiteSubcover
  let : LinearOrder 𝒱.I₀ := LinearOrder.lift' (Fintype.equivFin 𝒱.I₀) (Fintype.equivFin 𝒱.I₀).injective
  exact ⟨Scheme.OrderedAffineCover.mk (ι := 𝒱.I₀) (U := fun j => (𝒱.f j).opensRange)
    (isAffineOpen := fun j => isAffineOpen_opensRange (𝒱.f j)) (iSup_eq_top := 𝒱.iSup_opensRange)⟩

theorem nonempty_iso_of_tensor_dual_iso_unit {X : Scheme.{0}} {M M' : X.Modules} (hM : Scheme.Modules.IsInvertible M)
    (e : M' ⊗ Scheme.Modules.dual M ≅ 𝟙_ X.Modules) : Nonempty (M' ≅ M) := by
  obtain ⟨u⟩ := hM.dual_monoidalV2.2
  exact ⟨(ρ_ M').symm ≪≫ whiskerLeftIso M' ((β_ _ _ ≪≫ u).symm) ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso e M ≪≫ λ_ M⟩

section Translations

variable {k : Type} [Field k] {A : Scheme.{0}} (f : A ⟶ Spec (CommRingCat.of k)) (L : RelativeGroupLaw k f)

theorem toUnitPt_eq_comp (x : Pt f) :
    toUnitPt f x = GoodReductionJacobian.schemeHomOverComp (𝟙 (Spec (CommRingCat.of k)))
      (by rw [Category.id_comp, specMap_algebraMap_self]) x :=
  Subtype.ext (Category.id_comp _).symm

theorem toUnitPt_mul (a b : Pt f) :
    toUnitPt f (L.mul _ a b) = L.mul (𝟙 _) (toUnitPt f a) (toUnitPt f b) := by
  rw [toUnitPt_eq_comp, toUnitPt_eq_comp, toUnitPt_eq_comp]
  exact L.mul_natural _ _ _ _ a b

theorem toUnitPt_one : toUnitPt f (L.one _) = L.one (𝟙 _) := by
  rw [toUnitPt_eq_comp]; exact L.one_natural _ _ _ _

variable (hc : L.IsCommutative)

theorem translation_add (P Q : L.AlgPoints hc k) :
    translation f L (toPoint (P + Q)) = translation f L (toPoint P) ≫ translation f L (toPoint Q) := by
  rw [(translation_eq_translate_toUnitPt_and_translate_eq_translation_ofUnitPt k f L).1,
    (translation_eq_translate_toUnitPt_and_translate_eq_translation_ofUnitPt k f L).1,
    (translation_eq_translate_toUnitPt_and_translate_eq_translation_ofUnitPt k f L).1,
    toPoint_add, toUnitPt_mul, L.translate_mul]

theorem translation_zero : translation f L (toPoint (0 : L.AlgPoints hc k)) = 𝟙 A := by
  rw [(translation_eq_translate_toUnitPt_and_translate_eq_translation_ofUnitPt k f L).1, toPoint_zero,
    toUnitPt_one, L.translate_one]

noncomputable abbrev trPull (P : L.AlgPoints hc k) : A.Modules ⥤ A.Modules :=
  Scheme.Modules.pullback (translation f L (toPoint P))

noncomputable def trPullAddIso (P Q : L.AlgPoints hc k) (N : A.Modules) :
    (trPull f L hc (P + Q)).obj N ≅ (trPull f L hc P).obj ((trPull f L hc Q).obj N) :=
  (Scheme.Modules.pullbackCongr (translation_add f L hc P Q)).app N ≪≫
    ((Scheme.Modules.pullbackComp (translation f L (toPoint P)) (translation f L (toPoint Q))).app N).symm

noncomputable def trPullZeroIso (N : A.Modules) : (trPull f L hc 0).obj N ≅ N :=
  (Scheme.Modules.pullbackCongr (translation_zero f L hc)).app N ≪≫ (Scheme.Modules.pullbackId A).app N

noncomputable def stabSub (N : A.Modules) : AddSubgroup (L.AlgPoints hc k) where
  carrier := {P | Nonempty ((trPull f L hc P).obj N ≅ N)}
  zero_mem' := ⟨trPullZeroIso f L hc N⟩
  add_mem' := by
    rintro P Q ⟨eP⟩ ⟨eQ⟩
    exact ⟨trPullAddIso f L hc P Q N ≪≫ (trPull f L hc P).mapIso eQ ≪≫ eP⟩
  neg_mem' := by
    rintro P ⟨eP⟩
    have e : N ≅ (trPull f L hc (-P)).obj N :=
      (trPullZeroIso f L hc N).symm ≪≫ (Scheme.Modules.pullbackCongr (by rw [neg_add_cancel])).app N ≪≫
        trPullAddIso f L hc (-P) P N ≪≫ (trPull f L hc (-P)).mapIso eP
    exact ⟨e.symm⟩

theorem mem_stabSub_iff (N : A.Modules) (P : L.AlgPoints hc k) :
    P ∈ stabSub f L hc N ↔ Nonempty ((trPull f L hc P).obj N ≅ N) := Iff.rfl

noncomputable abbrev phi (N : A.Modules) (P : L.AlgPoints hc k) : A.Modules :=
  (trPull f L hc P).obj N ⊗ Scheme.Modules.dual N

variable [IsAlgClosed k] (hA : AbelianSchemePropertyBundle k f) {N : A.Modules} (hN : Scheme.Modules.IsInvertible N)

include hA hN

theorem inPicZero_phi (P : L.AlgPoints hc k) : InPicZero f L (phi f L hc N P) := by
  have h := inPicZero_pullback_translate_tensor_dual k f L hc hA N hN (toUnitPt f (toPoint P))
  rwa [← (translation_eq_translate_toUnitPt_and_translate_eq_translation_ofUnitPt k f L).1] at h

theorem nonempty_phi_zero_iso : Nonempty (phi f L hc N 0 ≅ 𝟙_ A.Modules) := by
  obtain ⟨u⟩ := hN.dual_monoidalV2.2
  exact ⟨whiskerRightIso (trPullZeroIso f L hc N) _ ≪≫ u⟩

theorem nonempty_phi_add_iso (P Q : L.AlgPoints hc k) :
    Nonempty (phi f L hc N (P + Q) ≅ phi f L hc N P ⊗ phi f L hc N Q) := by
  obtain ⟨u⟩ := hN.dual_monoidalV2.2
  obtain ⟨sq⟩ := nonempty_pullback_translate_mul_tensor_iso k f L hc hA N hN (toUnitPt f (toPoint P)) (toUnitPt f (toPoint Q))
  have hPQ : translation f L (toPoint (P + Q)) =
      L.translate (L.mul (𝟙 _) (toUnitPt f (toPoint P)) (toUnitPt f (toPoint Q))) := by
    rw [(translation_eq_translate_toUnitPt_and_translate_eq_translation_ofUnitPt k f L).1, toPoint_add, toUnitPt_mul]
  have htr := (translation_eq_translate_toUnitPt_and_translate_eq_translation_ofUnitPt k f L).1
  have hP : translation f L (toPoint P) = L.translate (toUnitPt f (toPoint P)) := htr _
  have hQ : translation f L (toPoint Q) = L.translate (toUnitPt f (toPoint Q)) := htr _
  let D := Scheme.Modules.dual N
  refine ⟨?_⟩
  refine whiskerRightIso ((Scheme.Modules.pullbackCongr hPQ).app N) D ≪≫ (ρ_ _).symm ≪≫ whiskerLeftIso _ u.symm ≪≫
    shuffleIso _ D N D ≪≫ whiskerRightIso sq (D ⊗ D) ≪≫ shuffleIso _ _ D D ≪≫
    tensorIso (whiskerRightIso ((Scheme.Modules.pullbackCongr hP).app N).symm D)
      (whiskerRightIso ((Scheme.Modules.pullbackCongr hQ).app N).symm D)

theorem nonempty_tensorPow_phi_iso (P : L.AlgPoints hc k) :
    ∀ m : ℕ, Nonempty ((phi f L hc N P).tensorPow m ≅ phi f L hc N (m • P))
  | 0 => by
    obtain ⟨e⟩ := nonempty_phi_zero_iso f L hc hA hN
    rw [zero_nsmul]
    exact ⟨e.symm⟩
  | m + 1 => by
    obtain ⟨e⟩ := nonempty_tensorPow_phi_iso P m
    obtain ⟨a⟩ := nonempty_phi_add_iso f L hc hA hN (m • P) P
    rw [succ_nsmul]
    exact ⟨tensorIso e (Iso.refl _) ≪≫ a.symm⟩

theorem nonempty_tensorPow_phi_iso_unit (P : L.AlgPoints hc k) (m : ℕ) (hm : m • P = 0) :
    Nonempty ((phi f L hc N P).tensorPow m ≅ 𝟙_ A.Modules) := by
  obtain ⟨e⟩ := nonempty_tensorPow_phi_iso f L hc hA hN P m
  obtain ⟨e0⟩ := nonempty_phi_zero_iso f L hc hA hN
  rw [hm] at e
  exact ⟨e ≪≫ e0⟩

end Translations

section Restrict

variable {k : Type} [Field k] [IsAlgClosed k] {A : Scheme.{0}} (f : A ⟶ Spec (CommRingCat.of k))
  (L : RelativeGroupLaw k f) (hc : L.IsCommutative)
  {Y : Scheme.{0}} (fY : Y ⟶ Spec (CommRingCat.of k)) (j : Y ⟶ A) (hjf : j ≫ f = fY)
  (LY : RelativeGroupLaw k fY) (hcY : LY.IsCommutative)
  (hj : ∀ (T : Scheme.{0}) (t : T ⟶ Spec (CommRingCat.of k)) (P Q : SchemeHomOver t fY),
    (LY.mul t P Q).1 ≫ j =
      (L.mul t ⟨P.1 ≫ j, by rw [Category.assoc, hjf, P.2]⟩ ⟨Q.1 ≫ j, by rw [Category.assoc, hjf, Q.2]⟩).1)

include hc hjf hcY hj

noncomputable def jAlg : LY.AlgPoints hcY k →+ L.AlgPoints hc k :=
  AddMonoidHom.mk' (fun P => ofPoint ⟨(toPoint P).1 ≫ j, by rw [Category.assoc, hjf, (toPoint P).2]⟩) (by
    intro P Q
    apply GoodReductionJacobian.RelativeGroupLaw.AlgPoints.ext
    simp only [toPoint_ofPoint, toPoint_add]
    apply Subtype.ext
    exact hj _ _ _ _)

theorem translation_comp_j (P : LY.AlgPoints hcY k) :
    translation fY LY (toPoint P) ≫ j = j ≫ translation f L (toPoint (jAlg f L hc fY j hjf LY hcY hj P)) := by
  have h1 := hj Y fY RelativeGroupLaw.idPoint (constPt fY (toPoint P))
  have h2 := congrArg Subtype.val
    (L.mul_natural f fY j hjf RelativeGroupLaw.idPoint (constPt f (toPoint (jAlg f L hc fY j hjf LY hcY hj P))))
  simp only [GoodReductionJacobian.schemeHomOverComp_coe] at h2
  show (LY.mul fY RelativeGroupLaw.idPoint (constPt fY (toPoint P))).1 ≫ j =
    j ≫ (L.mul f RelativeGroupLaw.idPoint (constPt f (toPoint (jAlg f L hc fY j hjf LY hcY hj P)))).1
  rw [h1, h2]
  congr 2
  apply Subtype.ext
  show (fY ≫ (toPoint P).1) ≫ j = j ≫ f ≫ ((toPoint P).1 ≫ j)
  rw [← Category.assoc j f, hjf, Category.assoc]

variable {N : A.Modules} (hN : Scheme.Modules.IsInvertible N)

include hN

theorem nonempty_pullback_phi_iso (P : LY.AlgPoints hcY k) :
    Nonempty ((Scheme.Modules.pullback j).obj (phi f L hc N (jAlg f L hc fY j hjf LY hcY hj P)) ≅
      (trPull fY LY hcY P).obj ((Scheme.Modules.pullback j).obj N) ⊗
        Scheme.Modules.dual ((Scheme.Modules.pullback j).obj N)) := by
  obtain ⟨d⟩ := hN.pullback_dual_monoidalV2 j
  refine ⟨Scheme.Modules.pullbackTensorObjIso j _ _ ≪≫ tensorIso ?_ d⟩
  exact (Scheme.Modules.pullbackComp j (translation f L (toPoint (jAlg f L hc fY j hjf LY hcY hj P)))).app N ≪≫
    (Scheme.Modules.pullbackCongr (translation_comp_j f L hc fY j hjf LY hcY hj P).symm).app N ≪≫
    ((Scheme.Modules.pullbackComp (translation fY LY (toPoint P)) j).app N).symm

end Restrict

end TorsionTwist

open TorsionTwist in
theorem solution
    (k : Type) [Field k] [IsAlgClosed k] {A : Scheme.{0}} (f : A ⟶ Spec (CommRingCat.of k))
    (L : RelativeGroupLaw k f) (hA : AbelianSchemePropertyBundle k f)
    {Y : Scheme.{0}} (fY : Y ⟶ Spec (CommRingCat.of k)) (j : Y ⟶ A) [IsClosedImmersion j] (hjf : j ≫ f = fY)
    (LY : RelativeGroupLaw k fY) (hY : AbelianSchemePropertyBundle k fY)
    (hj : ∀ {T : Scheme.{0}} (t : T ⟶ Spec (CommRingCat.of k)) (P Q : SchemeHomOver t fY),
      (LY.mul t P Q).1 ≫ j =
        (L.mul t ⟨P.1 ≫ j, by rw [Category.assoc, hjf, P.2]⟩ ⟨Q.1 ≫ j, by rw [Category.assoc, hjf, Q.2]⟩).1)
    (n : ℕ) (hn : 1 ≤ n) (hdimY : topologicalKrullDim ↥Y = n) :
    ∃ Q : A.Modules, InPicZero f L Q ∧ (∃ m : ℕ, 0 < m ∧ Nonempty (Q.tensorPow m ≅ 𝟙_ A.Modules)) ∧
      ¬ Nonempty ((Scheme.Modules.pullback j).obj Q ≅ 𝟙_ Y.Modules) := by
  have hc : L.IsCommutative := hA.isCommutative L
  have hcY : LY.IsCommutative := hY.isCommutative LY
  have : IsProper fY := hY.proper
  have : CompactSpace ↥Y := QuasiCompact.compactSpace_of_compactSpace fY
  have : Nonempty ↥Y := ⟨(LY.one (𝟙 _)).1.base (IsLocalRing.closedPoint k)⟩
  have : GeometricallyIntegral fY := hY.geometricallyIntegral
  have : IsIntegral Y := GeometricallyIntegral.isIntegral_of_subsingleton fY
  by_contra H
  push Not at H

  obtain ⟨N, hN, hNfs⟩ := AbelianSchemePropertyBundle.exists_isInvertible_finiteBySections k f hA
  have hNY : Scheme.Modules.IsInvertible ((Scheme.Modules.pullback j).obj N) := hN.pullback j
  have hNYfs : ((Scheme.Modules.pullback j).obj N).FiniteBySections fY := by
    have h := Scheme.Modules.FiniteBySections.pullback_of_isFinite j hNfs
    rwa [hjf] at h

  have hdimfib : ∀ s : ↥(Spec (CommRingCat.of k)), topologicalKrullDim ↥(fY.base ⁻¹' {s}) = n := by
    intro s
    have : fY.base ⁻¹' {s} = Set.univ := Set.eq_univ_of_forall fun y => Subsingleton.elim _ _
    rw [this, IsHomeomorph.topologicalKrullDim_eq _ (Homeomorph.Set.univ ↥Y).isHomeomorph, hdimY]
  obtain ⟨ℓ, hℓp, hℓ⟩ : ∃ ℓ : ℕ, ℓ.Prime ∧ ((ℓ : ℕ) : k) ≠ 0 := by
    by_cases h2 : ((2 : ℕ) : k) = 0
    · refine ⟨3, Nat.prime_three, ?_⟩
      rw [show ((3 : ℕ) : k) = ((2 : ℕ) : k) + 1 by push_cast; norm_num, h2, zero_add]
      exact one_ne_zero
    · exact ⟨2, Nat.prime_two, h2⟩
  have : Fact ℓ.Prime := ⟨hℓp⟩
  obtain ⟨Z, hZ, hZiff⟩ := exists_isClosed_mem_iff_nonempty_pullback_translation_iso k fY LY hcY hY _ hNY
  have hstab : ∀ P : LY.AlgPoints hcY k, P ∈ stabSub fY LY hcY ((Scheme.Modules.pullback j).obj N) := by
    intro P
    refine AbelianSchemePropertyBundle.forall_mem_of_isClosed_of_forall_torsion_mem k fY LY hcY hY n hdimfib ℓ hℓ Z hZ
      (stabSub fY LY hcY ((Scheme.Modules.pullback j).obj N))
      (fun Q => (mem_stabSub_iff fY LY hcY _ Q).trans (hZiff Q).symm) ?_ P
    intro m Q hQ

    let QA := phi f L hc N (jAlg f L hc fY j hjf LY hcY (fun T => hj) Q)
    have h1 : InPicZero f L QA := inPicZero_phi f L hc hA hN _
    have h2 : Nonempty (QA.tensorPow (ℓ ^ m) ≅ 𝟙_ A.Modules) :=
      nonempty_tensorPow_phi_iso_unit f L hc hA hN _ (ℓ ^ m) (by rw [← map_nsmul, hQ, map_zero])
    obtain ⟨e⟩ := H QA h1 ⟨ℓ ^ m, pow_pos hℓp.pos m, h2⟩
    obtain ⟨e'⟩ := nonempty_pullback_phi_iso f L hc fY j hjf LY hcY (fun T => hj) hN Q
    exact nonempty_iso_of_tensor_dual_iso_unit hNY (e'.symm ≪≫ e)
  have hPic : InPicZero fY LY ((Scheme.Modules.pullback j).obj N) := by
    refine ⟨hNY, fun x => ?_⟩
    have h := (mem_stabSub_iff fY LY hcY _ _).mp (hstab (ofPoint (ofUnitPt fY x)))
    rwa [trPull, toPoint_ofPoint, ← (translation_eq_translate_toUnitPt_and_translate_eq_translation_ofUnitPt k fY LY).2 x] at h

  have hNY1 : Nonempty ((Scheme.Modules.pullback j).obj N ≅ 𝟙_ Y.Modules) := by
    by_contra hne
    have hsub := subsingleton_sections_of_inPicZero_of_not_iso_unit k fY LY hcY hY _ hPic hne
    obtain ⟨N', 𝔓, -⟩ := hNYfs
    obtain ⟨i, hi⟩ := exists_σ_ne_zero 𝔓
    exact hi (Subsingleton.elim _ _)
  obtain ⟨e1⟩ := hNY1

  obtain ⟨𝒦⟩ := nonempty_orderedAffineCover Y
  obtain ⟨q, hq, hχ⟩ := Scheme.Modules.FiniteBySections.exists_polynomial_coeff_pos_forall_eulerChar_tensorPow_eq_monoidalV2
    fY n hdimY _ hNY hNYfs 𝒦
  have hconst : ∀ m : ℕ, q.eval (m : ℚ) = q.eval ((0 : ℕ) : ℚ) := by
    intro m
    rw [← hχ m, ← hχ 0]
    congr 1
    exact eulerChar_congr fY (tensorPowMapIso e1 m ≪≫ unitTensorPowIso Y m ≪≫
      (unitTensorPowIso Y 0).symm ≪≫ (tensorPowMapIso e1 0).symm) 𝒦
  have hqC : q = Polynomial.C (q.eval ((0 : ℕ) : ℚ)) := by
    apply Polynomial.eq_of_infinite_eval_eq
    have hinf : Set.Infinite (Set.range (fun m : ℕ => (m : ℚ))) := Set.infinite_range_of_injective Nat.cast_injective
    exact hinf.mono (by rintro _ ⟨m, rfl⟩; simp only [Set.mem_ofPred_eq, Polynomial.eval_C]; exact hconst m)
  rw [hqC, Polynomial.coeff_C, ite_eq_right (by omega)] at hq
  exact lt_irrefl _ hq
end S_AlgebraicGeometry_Polarisation_exists_inPicZero_tensorPow_iso_unit_not_nonempty_pullback_iso_unit_of_isClosedImmersion
end FermatProofs
section


open CategoryTheory CategoryTheory.Limits MonoidalCategory AlgebraicGeometry NeronModelInfra GoodReductionJacobian
  AlgebraicGeometry.Polarisation

theorem AlgebraicGeometry.Polarisation.exists_inPicZero_tensorPow_iso_unit_not_nonempty_pullback_iso_unit_of_isClosedImmersion
    (k : Type) [Field k] [IsAlgClosed k] {A : Scheme.{0}} (f : A ⟶ Spec (CommRingCat.of k))
    (L : RelativeGroupLaw k f) (hA : AbelianSchemePropertyBundle k f)
    {Y : Scheme.{0}} (fY : Y ⟶ Spec (CommRingCat.of k)) (j : Y ⟶ A) [IsClosedImmersion j] (hjf : j ≫ f = fY)
    (LY : RelativeGroupLaw k fY) (hY : AbelianSchemePropertyBundle k fY)
    (hj : ∀ {T : Scheme.{0}} (t : T ⟶ Spec (CommRingCat.of k)) (P Q : SchemeHomOver t fY),
      (LY.mul t P Q).1 ≫ j =
        (L.mul t ⟨P.1 ≫ j, by rw [Category.assoc, hjf, P.2]⟩ ⟨Q.1 ≫ j, by rw [Category.assoc, hjf, Q.2]⟩).1)
    (n : ℕ) (hn : 1 ≤ n) (hdimY : topologicalKrullDim ↥Y = n) :
    ∃ Q : A.Modules, InPicZero f L Q ∧ (∃ m : ℕ, 0 < m ∧ Nonempty (Q.tensorPow m ≅ 𝟙_ A.Modules)) ∧
      ¬ Nonempty ((Scheme.Modules.pullback j).obj Q ≅ 𝟙_ Y.Modules) := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_Polarisation_exists_inPicZero_tensorPow_iso_unit_not_nonempty_pullback_iso_unit_of_isClosedImmersion.solution
end
