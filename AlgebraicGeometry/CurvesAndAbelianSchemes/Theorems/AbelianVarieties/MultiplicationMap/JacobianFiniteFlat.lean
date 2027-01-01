import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.QuasiFinite.FibrewiseCriterion
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.MultiplicationMap.JacobianFibreCompatibility
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.AbelianSchemes.JacobianFibre
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.RelativeGroupLaw.JacobianFibreCommutative
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.MultiplicationMap.JacobianQuasiFiniteOverField
import AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.CommutativeAlgebra.FiberLocalizationQuotient
import AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.Schemes.FibreStalk
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.MultiplicationMap.JacobianFlatOfFinite
namespace FermatProofs.S_GoodReductionJacobian_RelativeGroupLaw_locallyQuasiFinite_schemeNsmul

open CategoryTheory AlgebraicGeometry NeronModelInfra GoodReductionJacobian

set_option maxHeartbeats 3200000 in

theorem solution
    {R : Type} [CommRing R] [IsNoetherianRing R]
    {J : Scheme.{0}} {f : J ⟶ Spec (CommRingCat.of R)} (L : RelativeGroupLaw R f)
    (hJ : AbelianSchemePropertyBundle R f)
    (hcomm : ∀ {T : Scheme.{0}} (t : T ⟶ Spec (CommRingCat.of R)) (x y : SchemeHomOver t f),
      L.mul t x y = L.mul t y x)
    (n : ℕ) (hn : 0 < n) :
    LocallyQuasiFinite (L.schemeNsmul n) := by
  apply AlgebraicGeometry.locallyQuasiFinite_of_forall_locallyQuasiFinite_schemeFibreEndo f (L.schemeNsmul n)
    (L.schemeNsmul_over n)
  intro s
  rw [← GoodReductionJacobian.RelativeGroupLaw.fibre_schemeNsmul_eq_schemeFibreEndo L s n]
  exact GoodReductionJacobian.RelativeGroupLaw.locallyQuasiFinite_schemeNsmul_of_field (L.fibre s)
    (GoodReductionJacobian.abelianSchemePropertyBundle_fibreStr hJ s)
    (fun t' x y => GoodReductionJacobian.RelativeGroupLaw.fibre_mul_comm L hcomm s t' x y) n hn
end S_GoodReductionJacobian_RelativeGroupLaw_locallyQuasiFinite_schemeNsmul
end FermatProofs
section

open CategoryTheory AlgebraicGeometry NeronModelInfra GoodReductionJacobian
set_option maxHeartbeats 800000 in

theorem GoodReductionJacobian.RelativeGroupLaw.locallyQuasiFinite_schemeNsmul
    {R : Type} [CommRing R] [IsNoetherianRing R]
    {J : Scheme.{0}} {f : J ⟶ Spec (CommRingCat.of R)} (L : RelativeGroupLaw R f)
    (hJ : AbelianSchemePropertyBundle R f)
    (hcomm : ∀ {T : Scheme.{0}} (t : T ⟶ Spec (CommRingCat.of R)) (x y : SchemeHomOver t f),
      L.mul t x y = L.mul t y x)
    (n : ℕ) (hn : 0 < n) :
    LocallyQuasiFinite (L.schemeNsmul n) := by p2m_exact_reverting @_root_.FermatProofs.S_GoodReductionJacobian_RelativeGroupLaw_locallyQuasiFinite_schemeNsmul.solution
end
namespace FermatProofs.S_AlgebraicGeometry_ker_fiberIota_stalkMap_eq_maximalIdeal_map

set_option maxHeartbeats 6400000

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TensorProduct

noncomputable section

namespace FiberInclusionStalkKernel

abbrev FiberInclusionStalkMapKer : Prop :=
  ∀ (R : Type) [CommRing R] {X : Scheme.{0}} (f : X ⟶ Spec (CommRingCat.of R))
    (s : Spec (CommRingCat.of R)) (q : f.fiber s),
    RingHom.ker ((f.fiberι s).stalkMap q).hom =
      (IsLocalRing.maximalIdeal
        ((Spec (CommRingCat.of R)).presheaf.stalk (f.base ((f.fiberι s).base q)))).map
        (f.stalkMap ((f.fiberι s).base q)).hom

theorem map_stalkMap_congr_point {S X : Scheme.{0}} (f : X ⟶ S) (y y' : X)
    (hyy' : y = y') :
    ((IsLocalRing.maximalIdeal (S.presheaf.stalk (f.base y))).map (f.stalkMap y).hom).map
        (X.presheaf.stalkCongr (.of_eq hyy')).hom.hom =
      (IsLocalRing.maximalIdeal (S.presheaf.stalk (f.base y'))).map (f.stalkMap y').hom := by
  subst hyy'
  simp [TopCat.Presheaf.stalkCongr, TopCat.Presheaf.stalkSpecializes_refl, Ideal.map_id]

abbrev FiberInclusionStalkMapKerAffine : Prop :=
  ∀ (R : Type) (S : Type) [CommRing R] [CommRing S] [Algebra R S]
    (s : Spec (CommRingCat.of R))
    (q : (Spec.map (CommRingCat.ofHom (algebraMap R S))).fiber s),
    RingHom.ker (((Spec.map (CommRingCat.ofHom (algebraMap R S))).fiberι s).stalkMap q).hom =
      (IsLocalRing.maximalIdeal
        ((Spec (CommRingCat.of R)).presheaf.stalk
          ((Spec.map (CommRingCat.ofHom (algebraMap R S))).base
            (((Spec.map (CommRingCat.ofHom (algebraMap R S))).fiberι s).base q)))).map
        ((Spec.map (CommRingCat.ofHom (algebraMap R S))).stalkMap
          (((Spec.map (CommRingCat.ofHom (algebraMap R S))).fiberι s).base q)).hom

theorem kerEq_of_congr_hom {S X : Scheme.{0}} (f f' : X ⟶ S) (hff' : f = f')
    (s : S) (q : f.fiber s)
    (hall : ∀ q' : f'.fiber s, RingHom.ker ((f'.fiberι s).stalkMap q').hom =
      (IsLocalRing.maximalIdeal (S.presheaf.stalk (f'.base ((f'.fiberι s).base q')))).map
        (f'.stalkMap ((f'.fiberι s).base q')).hom) :
    RingHom.ker ((f.fiberι s).stalkMap q).hom =
      (IsLocalRing.maximalIdeal (S.presheaf.stalk (f.base ((f.fiberι s).base q)))).map
        (f.stalkMap ((f.fiberι s).base q)).hom := by
  subst hff'; exact hall q

theorem ker_hom_comp_comap {A B C : CommRingCat.{0}} (f : A ⟶ B) (g : B ⟶ C) :
    RingHom.ker (f ≫ g).hom = (RingHom.ker g.hom).comap f.hom := by
  rw [CommRingCat.hom_comp, ← RingHom.comap_ker]

theorem comap_map_of_isIso {A B : CommRingCat.{0}} (f : A ⟶ B) [IsIso f]
    (I : Ideal A) : (I.map f.hom).comap f.hom = I :=
  Ideal.comap_map_of_bijective _ (ConcreteCategory.bijective_of_isIso f)

theorem ker_stalkMap_comp_strip {X Y Z : Scheme.{0}} (f : X ⟶ Y) (g : Y ⟶ Z)
    (x : X) [IsIso (f.stalkMap x)] :
    RingHom.ker ((f ≫ g).stalkMap x).hom = RingHom.ker (g.stalkMap (f x)).hom := by
  rw [Scheme.Hom.stalkMap_comp]
  exact RingHom.ker_comp_of_injective _ (ConcreteCategory.bijective_of_isIso (f.stalkMap x)).1

theorem ker_stalkMap_comp_peel {X Y Z : Scheme.{0}} (f : X ⟶ Y) (g : Y ⟶ Z)
    (x : X) :
    RingHom.ker ((f ≫ g).stalkMap x).hom =
      (RingHom.ker (f.stalkMap x).hom).comap (g.stalkMap (f x)).hom := by
  rw [Scheme.Hom.stalkMap_comp]
  exact (RingHom.comap_ker (f.stalkMap x).hom (g.stalkMap (f x)).hom).symm

theorem kerEq_of_openImmersion {S X Z : Scheme.{0}} (f : X ⟶ S) (m : Z ⟶ X)
    [IsOpenImmersion m] (s : S) (q : f.fiber s)
    (hq : (f.fiberι s) q ∈ Set.range m)
    (hall : ∀ w : (m ≫ f).fiber s,
      RingHom.ker (((m ≫ f).fiberι s).stalkMap w).hom =
        (IsLocalRing.maximalIdeal
          (S.presheaf.stalk ((m ≫ f) (((m ≫ f).fiberι s) w)))).map
          ((m ≫ f).stalkMap (((m ≫ f).fiberι s) w)).hom) :
    RingHom.ker ((f.fiberι s).stalkMap q).hom =
      (IsLocalRing.maximalIdeal (S.presheaf.stalk (f ((f.fiberι s) q)))).map
        (f.stalkMap ((f.fiberι s) q)).hom := by
  have : IsOpenImmersion (pullback.snd m (f.fiberι s)) :=
    MorphismProperty.pullback_snd _ _ inferInstance
  have : IsOpenImmersion
      (pullbackRightPullbackFstIso f (S.fromSpecResidueField s) m).hom :=
    inferInstance

  obtain ⟨w', hw'⟩ : q ∈ Set.range (pullback.snd m (f.fiberι s)) := by
    rw [Scheme.Pullback.range_snd]; exact hq
  subst hw'
  have : IsIso ((pullbackRightPullbackFstIso f (S.fromSpecResidueField s)
      m).hom.stalkMap w') :=
    inferInstance

  have hcomm : pullback.snd m (f.fiberι s) ≫ f.fiberι s =
      (pullbackRightPullbackFstIso f (S.fromSpecResidueField s) m).hom ≫
        ((m ≫ f).fiberι s ≫ m) :=
    (Iso.inv_comp_eq _).mp
      (pullbackRightPullbackFstIso_inv_snd_fst f (S.fromSpecResidueField s) m)

  have hpt : (f.fiberι s) ((pullback.snd m (f.fiberι s)) w') =
      m (((m ≫ f).fiberι s)
        ((pullbackRightPullbackFstIso f (S.fromSpecResidueField s) m).hom w')) := by
    have h1 := congrArg (· w') hcomm
    simp only [Scheme.Hom.comp_apply] at h1; exact h1

  have hker := congrArg (fun φ => RingHom.ker (CommRingCat.Hom.hom φ))
    (Scheme.Hom.stalkMap_congr_hom _ _ hcomm w')
  dsimp only at hker

  rw [ker_stalkMap_comp_strip (pullback.snd m (f.fiberι s)) (f.fiberι s) w',
    ker_hom_comp_comap] at hker

  have hinner : RingHom.ker (((pullbackRightPullbackFstIso f (S.fromSpecResidueField s)
        m).hom ≫ ((m ≫ f).fiberι s ≫ m)).stalkMap w').hom =
      ((IsLocalRing.maximalIdeal
          (S.presheaf.stalk (f ((f.fiberι s) ((pullback.snd m (f.fiberι s)) w'))))).map
        (f.stalkMap ((f.fiberι s) ((pullback.snd m (f.fiberι s)) w'))).hom).map
        (X.presheaf.stalkCongr (.of_eq hpt)).hom.hom := by
    rw [ker_stalkMap_comp_strip
        (pullbackRightPullbackFstIso f (S.fromSpecResidueField s) m).hom
        ((m ≫ f).fiberι s ≫ m) w']
    rw [ker_stalkMap_comp_peel]

    erw [hall ((pullbackRightPullbackFstIso f (S.fromSpecResidueField s) m).hom w')]
    rw [Scheme.Hom.stalkMap_comp]
    erw [← Ideal.map_map, comap_map_of_isIso (m.stalkMap _),
      ← map_stalkMap_congr_point f _ _ hpt]

  exact hker.trans ((congrArg _ hinner).trans
    (comap_map_of_isIso (X.presheaf.stalkCongr (.of_eq hpt)).hom _))

theorem ker_of_affine (hAff : FiberInclusionStalkMapKerAffine) :
    FiberInclusionStalkMapKer := by
  intro R _ X f s q

  obtain ⟨V, hV, hxV, -⟩ :=
    exists_isAffineOpen_mem_and_subset (x := (f.fiberι s).base q) (U := ⊤) trivial
  have eVU : V ≤ f ⁻¹ᵁ ⊤ := by simp
  let : Algebra R ↑Γ(X, V) :=
    ((Scheme.ΓSpecIso (CommRingCat.of R)).inv ≫ f.appLE ⊤ V eVU).hom.toAlgebra
  have halg : algebraMap R ↑Γ(X, V) =
      ((Scheme.ΓSpecIso (CommRingCat.of R)).inv ≫ f.appLE ⊤ V eVU).hom := rfl

  have hm : Spec.map (CommRingCat.ofHom (algebraMap R ↑Γ(X, V))) = hV.fromSpec ≫ f := by
    rw [halg, CommRingCat.ofHom_hom, Spec.map_comp, ← Scheme.isoSpec_Spec_inv,
      ← IsAffineOpen.fromSpec_top,
      IsAffineOpen.SpecMap_appLE_fromSpec f
        (isAffineOpen_top (Spec (CommRingCat.of R))) hV eVU]

  have hq : (f.fiberι s) q ∈ Set.range hV.fromSpec :=
    ⟨hV.primeIdealOf ⟨(f.fiberι s) q, hxV⟩,
      hV.fromSpec_primeIdealOf ⟨(f.fiberι s) q, hxV⟩⟩

  refine kerEq_of_openImmersion f hV.fromSpec s q hq ?_

  intro w
  exact kerEq_of_congr_hom (hV.fromSpec ≫ f)
    (Spec.map (CommRingCat.ofHom (algebraMap R ↑Γ(X, V)))) hm.symm s w
    (fun w' => hAff R ↑Γ(X, V) s w')

theorem specStalkMap_toStalk {R S : Type} [CommRing R] [CommRing S]
    (φ : R →+* S) (p : Spec (CommRingCat.of S)) :
    StructureSheaf.toStalk R ((Spec.map (CommRingCat.ofHom φ)).base p) ≫
        (Spec.map (CommRingCat.ofHom φ)).stalkMap p =
      CommRingCat.ofHom φ ≫ StructureSheaf.toStalk S p :=
  stalkMap_toStalk (CommRingCat.ofHom φ) p

theorem wire_fibreIdeal_eq_pBq {R S : Type} [CommRing R] [CommRing S] [Algebra R S]
    (x : Spec (CommRingCat.of S)) :
    (IsLocalRing.maximalIdeal (↑((Spec (CommRingCat.of R)).presheaf.stalk
        ((Spec.map (CommRingCat.ofHom (algebraMap R S))).base x)))).map
      ((Spec.map (CommRingCat.ofHom (algebraMap R S))).stalkMap x).hom =
    (((Spec.map (CommRingCat.ofHom (algebraMap R S))).base x).asIdeal.map (algebraMap R S)).map
      (StructureSheaf.toStalk S x).hom := by
  let : Algebra R
      (↑((Spec (CommRingCat.of R)).presheaf.stalk
        ((Spec.map (CommRingCat.ofHom (algebraMap R S))).base x))) :=
    (StructureSheaf.toStalk R ((Spec.map (CommRingCat.ofHom (algebraMap R S))).base x)).hom.toAlgebra
  let : Algebra S (↑((Spec (CommRingCat.of S)).presheaf.stalk x)) :=
    (StructureSheaf.toStalk S x).hom.toAlgebra
  have : IsLocalization.AtPrime
      (↑((Spec (CommRingCat.of R)).presheaf.stalk
        ((Spec.map (CommRingCat.ofHom (algebraMap R S))).base x)))
      ((Spec.map (CommRingCat.ofHom (algebraMap R S))).base x).asIdeal :=
    StructureSheaf.IsLocalization.to_stalk R
      ((Spec.map (CommRingCat.ofHom (algebraMap R S))).base x)
  exact maximalIdeal_map_eq (B := S)
    ((Spec.map (CommRingCat.ofHom (algebraMap R S))).base x).asIdeal
    (↑((Spec (CommRingCat.of S)).presheaf.stalk x))
    (↑((Spec (CommRingCat.of R)).presheaf.stalk
      ((Spec.map (CommRingCat.ofHom (algebraMap R S))).base x)))
    ((Spec.map (CommRingCat.ofHom (algebraMap R S))).stalkMap x).hom
    (congrArg CommRingCat.Hom.hom (specStalkMap_toStalk (algebraMap R S) x))

theorem ker_specIncludeRight_stalkMap {R S : Type} [CommRing R] [CommRing S]
    [Algebra R S] (s : PrimeSpectrum R) (Q : Spec (CommRingCat.of (s.asIdeal.Fiber S)))
    [hLO : ((Spec.map (CommRingCat.ofHom (RingHomClass.toRingHom
      (Algebra.TensorProduct.includeRight
        (R := R) (A := s.asIdeal.ResidueField) (B := S))))).base Q).asIdeal.LiesOver
      s.asIdeal] :
    RingHom.ker ((Spec.map (CommRingCat.ofHom (RingHomClass.toRingHom
        (Algebra.TensorProduct.includeRight
          (R := R) (A := s.asIdeal.ResidueField) (B := S))))).stalkMap Q).hom =
      (s.asIdeal.map (algebraMap R S)).map
        (StructureSheaf.toStalk S ((Spec.map (CommRingCat.ofHom (RingHomClass.toRingHom
          (Algebra.TensorProduct.includeRight
            (R := R) (A := s.asIdeal.ResidueField) (B := S))))).base Q)).hom := by

  let g := Spec.map (CommRingCat.ofHom (RingHomClass.toRingHom
    (Algebra.TensorProduct.includeRight
      (R := R) (A := s.asIdeal.ResidueField) (B := S))))
  let q : Ideal S := (g.base Q).asIdeal
  have : q.IsPrime := (g.base Q).isPrime
  let Bq := ↑((Spec (CommRingCat.of S)).presheaf.stalk (g.base Q))
  let Fq := ↑((Spec (CommRingCat.of (s.asIdeal.Fiber S))).presheaf.stalk Q)

  let : Algebra S Bq := (StructureSheaf.toStalk S (g.base Q)).hom.toAlgebra
  let : Algebra (s.asIdeal.Fiber S) Fq :=
    (StructureSheaf.toStalk (s.asIdeal.Fiber S) Q).hom.toAlgebra
  have : IsLocalization.AtPrime Bq q := StructureSheaf.IsLocalization.to_stalk S (g.base Q)
  have : IsLocalization.AtPrime Fq Q.asIdeal :=
    StructureSheaf.IsLocalization.to_stalk (s.asIdeal.Fiber S) Q

  let pBq : Ideal Bq := (s.asIdeal.map (algebraMap R S)).map (algebraMap S Bq)
  let : Algebra (s.asIdeal.Fiber S) (Bq ⧸ pBq) :=
    (fiberToLocalizedFiber s.asIdeal q Bq).toAlgebra

  have hQq : Q.asIdeal.comap (Algebra.TensorProduct.includeRight
      (R := R) (A := s.asIdeal.ResidueField) (B := S)).toRingHom = q := by
    rw [← PrimeSpectrum.comap_asIdeal]; rfl
  have : IsLocalization Q.asIdeal.primeCompl (Bq ⧸ pBq) :=
    isLocalization_fiberEval s.asIdeal q Q.asIdeal Bq hQq

  let e : Fq ≃ₐ[s.asIdeal.Fiber S] Bq ⧸ pBq :=
    IsLocalization.algEquiv Q.asIdeal.primeCompl Fq (Bq ⧸ pBq)

  have hkey : e.toAlgHom.toRingHom.comp (g.stalkMap Q).hom = Ideal.Quotient.mk pBq := by
    refine IsLocalization.ringHom_ext (M := q.primeCompl) (R := S) (S := Bq) ?_

    rw [RingHom.comp_assoc]
    have hyp113 : (g.stalkMap Q).hom.comp (algebraMap S Bq) =
        (algebraMap (s.asIdeal.Fiber S) Fq).comp
          (Algebra.TensorProduct.includeRight
            (R := R) (A := s.asIdeal.ResidueField) (B := S)).toRingHom :=
      congrArg CommRingCat.Hom.hom (specStalkMap_toStalk
        (RingHomClass.toRingHom (Algebra.TensorProduct.includeRight
          (R := R) (A := s.asIdeal.ResidueField) (B := S))) Q)
    rw [hyp113, ← RingHom.comp_assoc]

    have hecomm : e.toAlgHom.toRingHom.comp (algebraMap (s.asIdeal.Fiber S) Fq) =
        fiberToLocalizedFiber s.asIdeal q Bq :=
      RingHom.ext fun y => e.commutes y
    rw [hecomm]
    ext b
    exact kmfloorsGlue_fiberEval_one_tmul s.asIdeal q Bq b

  show RingHom.ker (g.stalkMap Q).hom = pBq
  calc RingHom.ker (g.stalkMap Q).hom
      = RingHom.ker (e.toAlgHom.toRingHom.comp (g.stalkMap Q).hom) :=
        (RingHom.ker_comp_of_injective _
          (EquivLike.injective e.toRingEquiv)).symm
    _ = RingHom.ker (Ideal.Quotient.mk pBq) := by rw [hkey]
    _ = pBq := Ideal.mk_ker

theorem kerEq_congr_ι {S X W : Scheme.{0}} (f : X ⟶ S) (ι ι' : W ⟶ X)
    (hι : ι = ι') (q : W)
    (h : RingHom.ker (ι'.stalkMap q).hom =
      (IsLocalRing.maximalIdeal (S.presheaf.stalk (f.base (ι'.base q)))).map
        (f.stalkMap (ι'.base q)).hom) :
    RingHom.ker (ι.stalkMap q).hom =
      (IsLocalRing.maximalIdeal (S.presheaf.stalk (f.base (ι.base q)))).map
        (f.stalkMap (ι.base q)).hom := by
  subst hι; exact h

theorem affineKer_discharge : FiberInclusionStalkMapKerAffine := by
  intro R S _ _ _ s q

  refine kerEq_congr_ι (Spec.map (CommRingCat.ofHom (algebraMap R S)))
    ((Spec.map (CommRingCat.ofHom (algebraMap R S))).fiberι s)
    ((fiberSpecTensorIso R S s).hom ≫
      Spec.map (CommRingCat.ofHom (RingHomClass.toRingHom
        (Algebra.TensorProduct.includeRight
          (R := R) (A := s.asIdeal.ResidueField) (B := S)))))
    (fiberSpecTensorIso_hom_includeRight R S s).symm q ?_

  rw [ker_stalkMap_comp_strip (fiberSpecTensorIso R S s).hom
    (Spec.map (CommRingCat.ofHom (RingHomClass.toRingHom
      (Algebra.TensorProduct.includeRight
        (R := R) (A := s.asIdeal.ResidueField) (B := S))))) q]

  have hfx : (Spec.map (CommRingCat.ofHom (algebraMap R S))).base
      (((fiberSpecTensorIso R S s).hom ≫
        Spec.map (CommRingCat.ofHom (RingHomClass.toRingHom
          (Algebra.TensorProduct.includeRight
            (R := R) (A := s.asIdeal.ResidueField) (B := S))))).base q) = s := by
    have hmem : ((Spec.map (CommRingCat.ofHom (algebraMap R S))).fiberι s) q ∈
        Set.range ((Spec.map (CommRingCat.ofHom (algebraMap R S))).fiberι s) := ⟨q, rfl⟩
    rw [Scheme.Hom.range_fiberι] at hmem
    exact fiberSpecTensorIso_hom_includeRight R S s ▸ hmem

  erw [wire_fibreIdeal_eq_pBq (R := R) (S := S)
    (((fiberSpecTensorIso R S s).hom ≫
      Spec.map (CommRingCat.ofHom (RingHomClass.toRingHom
        (Algebra.TensorProduct.includeRight
          (R := R) (A := s.asIdeal.ResidueField) (B := S))))).base q)]
  rw [congrArg PrimeSpectrum.asIdeal hfx]

  have : ((Spec.map (CommRingCat.ofHom (RingHomClass.toRingHom
      (Algebra.TensorProduct.includeRight
        (R := R) (A := s.asIdeal.ResidueField) (B := S))))).base
      ((fiberSpecTensorIso R S s).hom q)).asIdeal.LiesOver s.asIdeal :=
    ⟨(congrArg PrimeSpectrum.asIdeal hfx).symm⟩
  exact ker_specIncludeRight_stalkMap (R := R) (S := S) s
    ((fiberSpecTensorIso R S s).hom q)

end FiberInclusionStalkKernel

end

open CategoryTheory AlgebraicGeometry FiberInclusionStalkKernel in

theorem solution
    {R : Type} [CommRing R] {X : Scheme.{0}} (f : X ⟶ Spec (CommRingCat.of R))
    (s : Spec (CommRingCat.of R)) (q : f.fiber s) :
    RingHom.ker ((f.fiberι s).stalkMap q).hom =
      (IsLocalRing.maximalIdeal
        ((Spec (CommRingCat.of R)).presheaf.stalk (f.base ((f.fiberι s).base q)))).map
        (f.stalkMap ((f.fiberι s).base q)).hom := by
  exact (FiberInclusionStalkKernel.ker_of_affine FiberInclusionStalkKernel.affineKer_discharge) R f s q
end S_AlgebraicGeometry_ker_fiberIota_stalkMap_eq_maximalIdeal_map
end FermatProofs
section

open CategoryTheory AlgebraicGeometry

theorem AlgebraicGeometry.ker_fiberIota_stalkMap_eq_maximalIdeal_map
    {R : Type} [CommRing R] {X : Scheme.{0}} (f : X ⟶ Spec (CommRingCat.of R))
    (s : Spec (CommRingCat.of R)) (q : f.fiber s) :
    RingHom.ker ((f.fiberι s).stalkMap q).hom =
      (IsLocalRing.maximalIdeal
        ((Spec (CommRingCat.of R)).presheaf.stalk (f.base ((f.fiberι s).base q)))).map
        (f.stalkMap ((f.fiberι s).base q)).hom := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_ker_fiberIota_stalkMap_eq_maximalIdeal_map.solution
end
namespace FermatProofs.S_AlgebraicGeometry_flat_stalkQuotient_of_forall_flat_schemeFibreEndo

set_option maxHeartbeats 6400000

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

noncomputable section

namespace StalkFibreFlatness

abbrev SchemeEndoFibrewiseFlat {S X : Scheme.{0}} (f : X ⟶ S) (h : X ⟶ X)
    (hcomm : h ≫ f = f) : Prop :=
  ∀ s : S, Flat (schemeFibreEndo f h hcomm s)

abbrev StalkQuotientFlatOfFibrewiseFlat : Prop :=
  ∀ (R : Type) [CommRing R] {A : Scheme.{0}} (f : A ⟶ Spec (CommRingCat.of R))
    (h : A ⟶ A) (hcomm : h ≫ f = f) [Smooth f] [IsSeparated f] (x : A),
    SchemeEndoFibrewiseFlat f h hcomm →
    letI := (f.stalkMap (h.base x)).hom.toAlgebra
    letI := (h.stalkMap x).hom.toAlgebra
    letI := ((h.stalkMap x).hom.comp (f.stalkMap (h.base x)).hom).toAlgebra
    haveI : IsScalarTower ((Spec (CommRingCat.of R)).presheaf.stalk (f.base (h.base x)))
        (A.presheaf.stalk (h.base x)) (A.presheaf.stalk x) := .of_algebraMap_eq' rfl
    letI := Ideal.Quotient.algebraQuotientOfLEComap
      (p := (IsLocalRing.maximalIdeal
        ((Spec (CommRingCat.of R)).presheaf.stalk (f.base (h.base x)))).map
        (f.stalkMap (h.base x)).hom)
      (P := (IsLocalRing.maximalIdeal
        ((Spec (CommRingCat.of R)).presheaf.stalk (f.base (h.base x)))).map
        ((h.stalkMap x).hom.comp (f.stalkMap (h.base x)).hom))
      (by rw [← Ideal.map_le_iff_le_comap, Ideal.map_map]; exact le_rfl)
    Module.Flat ((A.presheaf.stalk (h.base x)) ⧸
        (IsLocalRing.maximalIdeal
          ((Spec (CommRingCat.of R)).presheaf.stalk (f.base (h.base x)))).map
          (f.stalkMap (h.base x)).hom)
      ((A.presheaf.stalk x) ⧸
        (IsLocalRing.maximalIdeal
          ((Spec (CommRingCat.of R)).presheaf.stalk (f.base (h.base x)))).map
          ((h.stalkMap x).hom.comp (f.stalkMap (h.base x)).hom))

@[scoped simp] theorem fibreEndo_fst {S X : Scheme.{0}} (f : X ⟶ S) (h : X ⟶ X)
    (hcomm : h ≫ f = f) (s : S) :
    schemeFibreEndo f h hcomm s ≫ Limits.pullback.fst _ _
      = Limits.pullback.fst _ _ ≫ h :=
  Limits.pullback.lift_fst _ _ _

theorem fiberι_fibreEndo {S X : Scheme.{0}} (f : X ⟶ S) (h : X ⟶ X)
    (hcomm : h ≫ f = f) (s : S) (p : f.fiber s) :
    f.fiberι s (schemeFibreEndo f h hcomm s p) = h (f.fiberι s p) := by
  have h1 : (schemeFibreEndo f h hcomm s ≫ f.fiberι s) p = (f.fiberι s ≫ h) p :=
    congrArg (fun g : f.fiber s ⟶ X => g p) (fibreEndo_fst f h hcomm s)
  rwa [Scheme.Hom.comp_apply, Scheme.Hom.comp_apply] at h1

def asFiberOfImage {S X : Scheme.{0}} (f : X ⟶ S) (h : X ⟶ X) (hcomm : h ≫ f = f)
    (x : X) : f.fiber (f.base (h.base x)) :=
  (f.fiberHomeo (f.base (h.base x))).symm
    ⟨x, show f x = f.base (h.base x) by rw [← Scheme.Hom.comp_apply, hcomm]⟩

@[scoped simp] theorem fiberι_asFiberOf {S X : Scheme.{0}} (f : X ⟶ S) (h : X ⟶ X)
    (hcomm : h ≫ f = f) (x : X) :
    f.fiberι (f.base (h.base x)) (asFiberOfImage f h hcomm x) = x :=
  f.fiberι_fiberHomeo_symm _ _

abbrev FibreStalkEquivNaturality : Prop :=
  ∀ (R : Type) [CommRing R] {A : Scheme.{0}} (f : A ⟶ Spec (CommRingCat.of R))
    (h : A ⟶ A) (hcomm : h ≫ f = f) [Smooth f] [IsSeparated f] (x : A),
    letI := (f.stalkMap (h.base x)).hom.toAlgebra
    letI := (h.stalkMap x).hom.toAlgebra
    letI := ((h.stalkMap x).hom.comp (f.stalkMap (h.base x)).hom).toAlgebra
    haveI : IsScalarTower ((Spec (CommRingCat.of R)).presheaf.stalk (f.base (h.base x)))
        (A.presheaf.stalk (h.base x)) (A.presheaf.stalk x) := .of_algebraMap_eq' rfl
    letI := Ideal.Quotient.algebraQuotientOfLEComap
      (p := (IsLocalRing.maximalIdeal
        ((Spec (CommRingCat.of R)).presheaf.stalk (f.base (h.base x)))).map
        (f.stalkMap (h.base x)).hom)
      (P := (IsLocalRing.maximalIdeal
        ((Spec (CommRingCat.of R)).presheaf.stalk (f.base (h.base x)))).map
        ((h.stalkMap x).hom.comp (f.stalkMap (h.base x)).hom))
      (by rw [← Ideal.map_le_iff_le_comap, Ideal.map_map]; exact le_rfl)
    let p := asFiberOfImage f h hcomm x
    ∃ (e_hx : (f.fiber (f.base (h.base x))).presheaf.stalk
          ((schemeFibreEndo f h hcomm (f.base (h.base x))).base p)
        ≃+* ((A.presheaf.stalk (h.base x)) ⧸
          (IsLocalRing.maximalIdeal
            ((Spec (CommRingCat.of R)).presheaf.stalk (f.base (h.base x)))).map
            (f.stalkMap (h.base x)).hom))
      (e_p : (f.fiber (f.base (h.base x))).presheaf.stalk p
        ≃+* ((A.presheaf.stalk x) ⧸
          (IsLocalRing.maximalIdeal
            ((Spec (CommRingCat.of R)).presheaf.stalk (f.base (h.base x)))).map
            ((h.stalkMap x).hom.comp (f.stalkMap (h.base x)).hom))),
      (algebraMap ((A.presheaf.stalk (h.base x)) ⧸ _) ((A.presheaf.stalk x) ⧸ _)).comp
          e_hx.toRingHom
        = e_p.toRingHom.comp
          ((schemeFibreEndo f h hcomm (f.base (h.base x))).stalkMap p).hom

theorem stalkQuotientFlat_of_fibreStalkEquivNaturality (hNat : FibreStalkEquivNaturality) :
    StalkQuotientFlatOfFibrewiseFlat := by
  intro R _ A f h hcomm _ _ x hFib
  let := (f.stalkMap (h.base x)).hom.toAlgebra
  let := (h.stalkMap x).hom.toAlgebra
  let := ((h.stalkMap x).hom.comp (f.stalkMap (h.base x)).hom).toAlgebra
  have : IsScalarTower ((Spec (CommRingCat.of R)).presheaf.stalk (f.base (h.base x)))
      (A.presheaf.stalk (h.base x)) (A.presheaf.stalk x) := .of_algebraMap_eq' rfl
  let := Ideal.Quotient.algebraQuotientOfLEComap
    (p := (IsLocalRing.maximalIdeal
      ((Spec (CommRingCat.of R)).presheaf.stalk (f.base (h.base x)))).map
      (f.stalkMap (h.base x)).hom)
    (P := (IsLocalRing.maximalIdeal
      ((Spec (CommRingCat.of R)).presheaf.stalk (f.base (h.base x)))).map
      ((h.stalkMap x).hom.comp (f.stalkMap (h.base x)).hom))
    (by rw [← Ideal.map_le_iff_le_comap, Ideal.map_map]; exact le_rfl)

  obtain ⟨e_hx, e_p, hsq⟩ := hNat R f h hcomm x

  have := hFib (f.base (h.base x))
  have hφ : ((schemeFibreEndo f h hcomm (f.base (h.base x))).stalkMap
      (asFiberOfImage f h hcomm x)).hom.Flat :=
    Flat.stalkMap (schemeFibreEndo f h hcomm (f.base (h.base x))) _

  refine RingHom.flat_algebraMap_iff.mp ?_
  have hfact : (algebraMap _ _)
      = (e_p.toRingHom.comp ((schemeFibreEndo f h hcomm (f.base (h.base x))).stalkMap
          (asFiberOfImage f h hcomm x)).hom).comp e_hx.symm.toRingHom := by
    conv_lhs => rw [← RingHom.comp_id (algebraMap _ _),
      ← RingEquiv.toRingHom_comp_symm_toRingHom e_hx, ← RingHom.comp_assoc, hsq]
    rfl
  rw [hfact]
  exact (RingHom.Flat.of_bijective e_hx.symm.bijective).comp
    (hφ.comp (RingHom.Flat.of_bijective e_p.bijective))

abbrev FiberInclusionStalkMapKer : Prop :=
  ∀ (R : Type) [CommRing R] {X : Scheme.{0}} (f : X ⟶ Spec (CommRingCat.of R))
    (s : Spec (CommRingCat.of R)) (q : f.fiber s),
    RingHom.ker ((f.fiberι s).stalkMap q).hom =
      (IsLocalRing.maximalIdeal
        ((Spec (CommRingCat.of R)).presheaf.stalk (f.base ((f.fiberι s).base q)))).map
        (f.stalkMap ((f.fiberι s).base q)).hom

private theorem fiberιKer_trunkStump : FiberInclusionStalkMapKer := by
  intro R _ X f s q
  exact AlgebraicGeometry.ker_fiberIota_stalkMap_eq_maximalIdeal_map f s q

theorem fiberιStalkMap_surjective {X Y : Scheme.{0}} (f : X ⟶ Y) (s : Y)
    (q : f.fiber s) : Function.Surjective ((f.fiberι s).stalkMap q).hom :=
  (f.fiberι s).stalkMap_surjective q

theorem map_stalkMap_congr_point {S X : Scheme.{0}} (f : X ⟶ S) (y y' : X)
    (hyy' : y = y') :
    ((IsLocalRing.maximalIdeal (S.presheaf.stalk (f.base y))).map (f.stalkMap y).hom).map
        (X.presheaf.stalkCongr (.of_eq hyy')).hom.hom =
      (IsLocalRing.maximalIdeal (S.presheaf.stalk (f.base y'))).map (f.stalkMap y').hom := by
  subst hyy'
  simp [TopCat.Presheaf.stalkCongr, TopCat.Presheaf.stalkSpecializes_refl, Ideal.map_id]

theorem stalkMap_stalkCongr_nat {X : Scheme.{0}} (h : X ⟶ X) (y y' z : X)
    (hyy' : y = y') (hzy : z = h.base y) (hzy' : z = h.base y') (a : X.presheaf.stalk z) :
    (h.stalkMap y').hom ((X.presheaf.stalkCongr (.of_eq hzy')).hom a) =
      (X.presheaf.stalkCongr (.of_eq hyy')).hom
        ((h.stalkMap y).hom ((X.presheaf.stalkCongr (.of_eq hzy)).hom a)) := by
  subst hyy'; subst hzy
  simp only [TopCat.Presheaf.stalkCongr_hom, ← CommRingCat.comp_apply,
    TopCat.Presheaf.stalkSpecializes_refl, Category.comp_id]

theorem wire_fibreIdeal_congr_hom {S X : Scheme.{0}} (g g' : X ⟶ S) (hgg' : g = g')
    (y : X) :
    (IsLocalRing.maximalIdeal (S.presheaf.stalk (g.base y))).map (g.stalkMap y).hom =
      (IsLocalRing.maximalIdeal (S.presheaf.stalk (g'.base y))).map (g'.stalkMap y).hom := by
  subst hgg'; rfl

theorem exists_fibreStalk_equiv_quotient {X Y : Scheme.{0}} (f : X ⟶ Y) (s : Y) (q : f.fiber s)
    {I : Ideal (X.presheaf.stalk ((f.fiberι s).base q))}
    (hI : RingHom.ker ((f.fiberι s).stalkMap q).hom = I) :
    ∃ (e : (f.fiber s).presheaf.stalk q ≃+* (X.presheaf.stalk ((f.fiberι s).base q)) ⧸ I),
      ∀ a, e (((f.fiberι s).stalkMap q).hom a) = Ideal.Quotient.mk I a := by
  refine ⟨(((f.fiberι s).stalkMap q).hom.quotientKerEquivOfSurjective
    (fiberιStalkMap_surjective f s q)).symm.trans (Ideal.quotEquivOfEq hI), ?_⟩
  intro a
  simp only [RingEquiv.coe_trans, Function.comp_apply]
  rw [← Ideal.quotEquivOfEq_mk hI]
  congr 1
  exact (RingEquiv.symm_apply_eq _).mpr
    (RingHom.quotientKerEquivOfSurjective_apply_mk _ a).symm

theorem fibreStalkEquiv_transport {X Y : Scheme.{0}} (f : X ⟶ Y) (s : Y)
    (q : f.fiber s) (y' : X) (hyy' : (f.fiberι s).base q = y')
    {I' : Ideal (X.presheaf.stalk y')}
    (hI' : (RingHom.ker ((f.fiberι s).stalkMap q).hom).map
        (X.presheaf.stalkCongr (.of_eq hyy')).hom.hom = I') :
    ∃ (e : (f.fiber s).presheaf.stalk q ≃+* (X.presheaf.stalk y') ⧸ I'),
      e.toRingHom.comp ((f.fiberι s).stalkMap q).hom =
        (Ideal.Quotient.mk I').comp (X.presheaf.stalkCongr (.of_eq hyy')).hom.hom := by
  obtain ⟨e₀, he₀⟩ := exists_fibreStalk_equiv_quotient f s q
    (I := RingHom.ker ((f.fiberι s).stalkMap q).hom) rfl
  refine ⟨e₀.trans (Ideal.quotientEquiv _ I'
    (X.presheaf.stalkCongr (.of_eq hyy')).commRingCatIsoToRingEquiv hI'.symm),
    RingHom.ext fun a => ?_⟩
  simp only [RingEquiv.toRingHom_eq_coe, RingHom.coe_comp, RingHom.coe_coe,
    RingEquiv.coe_trans, Function.comp_apply, he₀ a]
  exact Ideal.quotientEquiv_mk _ _ _ _ a

theorem fibreStalkNaturality_of_ker (hKer : FiberInclusionStalkMapKer) :
    FibreStalkEquivNaturality := by
  intro R _ A f h hcomm _ _ x

  let := (f.stalkMap (h.base x)).hom.toAlgebra
  let := (h.stalkMap x).hom.toAlgebra
  let := ((h.stalkMap x).hom.comp (f.stalkMap (h.base x)).hom).toAlgebra
  have : IsScalarTower ((Spec (CommRingCat.of R)).presheaf.stalk (f.base (h.base x)))
      (A.presheaf.stalk (h.base x)) (A.presheaf.stalk x) := .of_algebraMap_eq' rfl
  let := Ideal.Quotient.algebraQuotientOfLEComap
    (p := (IsLocalRing.maximalIdeal
      ((Spec (CommRingCat.of R)).presheaf.stalk (f.base (h.base x)))).map
      (f.stalkMap (h.base x)).hom)
    (P := (IsLocalRing.maximalIdeal
      ((Spec (CommRingCat.of R)).presheaf.stalk (f.base (h.base x)))).map
      ((h.stalkMap x).hom.comp (f.stalkMap (h.base x)).hom))
    (by rw [← Ideal.map_le_iff_le_comap, Ideal.map_map]; exact le_rfl)

  intro p

  have hpt_p : (f.fiberι (f.base (h.base x))).base p = x :=
    fiberι_asFiberOf f h hcomm x
  have hpt_hx : (f.fiberι (f.base (h.base x))).base
      ((schemeFibreEndo f h hcomm (f.base (h.base x))).base p) = h.base x := by
    have h1 := fiberι_fibreEndo f h hcomm (f.base (h.base x)) p
    rw [hpt_p] at h1; exact h1

  have hI_hx :
      (RingHom.ker ((f.fiberι (f.base (h.base x))).stalkMap
        ((schemeFibreEndo f h hcomm (f.base (h.base x))).base p)).hom).map
          (A.presheaf.stalkCongr (.of_eq hpt_hx)).hom.hom =
        (IsLocalRing.maximalIdeal
          ((Spec (CommRingCat.of R)).presheaf.stalk (f.base (h.base x)))).map
          (f.stalkMap (h.base x)).hom := by
    rw [hKer R f (f.base (h.base x))
      ((schemeFibreEndo f h hcomm (f.base (h.base x))).base p)]
    exact map_stalkMap_congr_point f _ _ hpt_hx
  have hI_p :
      (RingHom.ker ((f.fiberι (f.base (h.base x))).stalkMap p).hom).map
          (A.presheaf.stalkCongr (.of_eq hpt_p)).hom.hom =
        (IsLocalRing.maximalIdeal
          ((Spec (CommRingCat.of R)).presheaf.stalk (f.base (h.base x)))).map
          ((h.stalkMap x).hom.comp (f.stalkMap (h.base x)).hom) := by
    rw [hKer R f (f.base (h.base x)) p, map_stalkMap_congr_point f _ _ hpt_p]

    have hcomp : (h.stalkMap x).hom.comp (f.stalkMap (h.base x)).hom
        = ((h ≫ f).stalkMap x).hom := by rw [Scheme.Hom.stalkMap_comp]; rfl
    rw [hcomp]
    exact (wire_fibreIdeal_congr_hom (h ≫ f) f hcomm x).symm

  obtain ⟨e_hx, hcomp_hx⟩ := fibreStalkEquiv_transport f (f.base (h.base x))
    ((schemeFibreEndo f h hcomm (f.base (h.base x))).base p) (h.base x) hpt_hx hI_hx
  obtain ⟨e_p, hcomp_p⟩ := fibreStalkEquiv_transport f (f.base (h.base x))
    p x hpt_p hI_p

  have hcomp_hx' := fun a => RingHom.congr_fun hcomp_hx a
  have hcomp_p' := fun a => RingHom.congr_fun hcomp_p a
  simp only [RingHom.comp_apply] at hcomp_hx' hcomp_p'
  refine ⟨e_hx, e_p, ?_⟩

  have hsurj := fiberιStalkMap_surjective f (f.base (h.base x))
    ((schemeFibreEndo f h hcomm (f.base (h.base x))).base p)
  rw [← RingHom.cancel_right hsurj]
  refine RingHom.ext fun a => ?_

  have hnat : ((schemeFibreEndo f h hcomm (f.base (h.base x))).stalkMap p).hom
      (((f.fiberι (f.base (h.base x))).stalkMap
        ((schemeFibreEndo f h hcomm (f.base (h.base x))).base p)).hom a) =
      ((f.fiberι (f.base (h.base x))).stalkMap p).hom
        ((h.stalkMap ((f.fiberι (f.base (h.base x))).base p)).hom
          ((A.presheaf.stalkCongr (.of_eq
            (fiberι_fibreEndo f h hcomm (f.base (h.base x)) p))).hom a)) := by
    have h1 := Scheme.Hom.stalkMap_congr_hom
      (schemeFibreEndo f h hcomm (f.base (h.base x)) ≫ f.fiberι (f.base (h.base x)))
      (f.fiberι (f.base (h.base x)) ≫ h)
      (fibreEndo_fst f h hcomm (f.base (h.base x))) p
    rw [Scheme.Hom.stalkMap_comp, Scheme.Hom.stalkMap_comp] at h1
    have h2 := congrArg (CommRingCat.Hom.hom · a) h1
    simp only [CommRingCat.hom_comp, RingHom.coe_comp, Function.comp_apply] at h2
    exact h2

  calc ((algebraMap _ _).comp e_hx.toRingHom).comp
          ((f.fiberι (f.base (h.base x))).stalkMap
            ((schemeFibreEndo f h hcomm (f.base (h.base x))).base p)).hom a
      = (algebraMap _ _) (e_hx.toRingHom
          (((f.fiberι (f.base (h.base x))).stalkMap
            ((schemeFibreEndo f h hcomm (f.base (h.base x))).base p)).hom a)) := by
        rw [RingHom.comp_apply, RingHom.comp_apply]
    _ = Ideal.Quotient.mk _ ((h.stalkMap x).hom
          ((A.presheaf.stalkCongr (.of_eq hpt_hx)).hom a)) := by
        rw [hcomp_hx' a]; exact Ideal.quotientMap_mk
    _ = Ideal.Quotient.mk _ ((A.presheaf.stalkCongr (.of_eq hpt_p)).hom
          ((h.stalkMap ((f.fiberι (f.base (h.base x))).base p)).hom
            ((A.presheaf.stalkCongr (.of_eq
              (fiberι_fibreEndo f h hcomm (f.base (h.base x)) p))).hom a))) :=
        congrArg _ (stalkMap_stalkCongr_nat h
          ((f.fiberι (f.base (h.base x))).base p) x _ hpt_p
          (fiberι_fibreEndo f h hcomm (f.base (h.base x)) p) hpt_hx a)
    _ = e_p.toRingHom (((f.fiberι (f.base (h.base x))).stalkMap p).hom
          ((h.stalkMap ((f.fiberι (f.base (h.base x))).base p)).hom
            ((A.presheaf.stalkCongr (.of_eq
              (fiberι_fibreEndo f h hcomm (f.base (h.base x)) p))).hom a))) :=
        (hcomp_p' _).symm
    _ = (e_p.toRingHom.comp
          ((schemeFibreEndo f h hcomm (f.base (h.base x))).stalkMap p).hom).comp
          ((f.fiberι (f.base (h.base x))).stalkMap
            ((schemeFibreEndo f h hcomm (f.base (h.base x))).base p)).hom a :=
        congrArg e_p.toRingHom hnat.symm

end StalkFibreFlatness
p2m_reactivate "FermatProofs.S_AlgebraicGeometry_flat_stalkQuotient_of_forall_flat_schemeFibreEndo.StalkFibreFlatness"

end
p2m_reactivate "FermatProofs.S_AlgebraicGeometry_flat_stalkQuotient_of_forall_flat_schemeFibreEndo.StalkFibreFlatness"

open CategoryTheory AlgebraicGeometry StalkFibreFlatness in
open CategoryTheory AlgebraicGeometry

theorem solution
    {R : Type} [CommRing R] {X : Scheme.{0}} (f : X ⟶ Spec (CommRingCat.of R))
    (h : X ⟶ X) (hcomm : h ≫ f = f) [Smooth f] [IsSeparated f] (x : X)
    (exists_place_above₆ : ∀ s, Flat (schemeFibreEndo f h hcomm s)) :
    letI := (f.stalkMap (h.base x)).hom.toAlgebra
    letI := (h.stalkMap x).hom.toAlgebra
    letI := ((h.stalkMap x).hom.comp (f.stalkMap (h.base x)).hom).toAlgebra
    haveI : IsScalarTower ((Spec (CommRingCat.of R)).presheaf.stalk (f.base (h.base x)))
        (X.presheaf.stalk (h.base x)) (X.presheaf.stalk x) := .of_algebraMap_eq' rfl
    letI := Ideal.Quotient.algebraQuotientOfLEComap
      (p := (IsLocalRing.maximalIdeal
        ((Spec (CommRingCat.of R)).presheaf.stalk (f.base (h.base x)))).map
        (f.stalkMap (h.base x)).hom)
      (P := (IsLocalRing.maximalIdeal
        ((Spec (CommRingCat.of R)).presheaf.stalk (f.base (h.base x)))).map
        ((h.stalkMap x).hom.comp (f.stalkMap (h.base x)).hom))
      (by rw [← Ideal.map_le_iff_le_comap, Ideal.map_map]; exact le_rfl)
    Module.Flat ((X.presheaf.stalk (h.base x)) ⧸
        (IsLocalRing.maximalIdeal
          ((Spec (CommRingCat.of R)).presheaf.stalk (f.base (h.base x)))).map
          (f.stalkMap (h.base x)).hom)
      ((X.presheaf.stalk x) ⧸
        (IsLocalRing.maximalIdeal
          ((Spec (CommRingCat.of R)).presheaf.stalk (f.base (h.base x)))).map
          ((h.stalkMap x).hom.comp (f.stalkMap (h.base x)).hom)) := by
  exact (StalkFibreFlatness.stalkQuotientFlat_of_fibreStalkEquivNaturality (StalkFibreFlatness.fibreStalkNaturality_of_ker StalkFibreFlatness.fiberιKer_trunkStump))
    R f h hcomm x (fun s => exists_place_above₆ s)
end S_AlgebraicGeometry_flat_stalkQuotient_of_forall_flat_schemeFibreEndo
end FermatProofs
section

open CategoryTheory AlgebraicGeometry

theorem AlgebraicGeometry.flat_stalkQuotient_of_forall_flat_schemeFibreEndo
    {R : Type} [CommRing R] {X : Scheme.{0}} (f : X ⟶ Spec (CommRingCat.of R))
    (h : X ⟶ X) (hcomm : h ≫ f = f) [Smooth f] [IsSeparated f] (x : X)
    (exists_place_above₆ : ∀ s, Flat (schemeFibreEndo f h hcomm s)) :
    letI := (f.stalkMap (h.base x)).hom.toAlgebra
    letI := (h.stalkMap x).hom.toAlgebra
    letI := ((h.stalkMap x).hom.comp (f.stalkMap (h.base x)).hom).toAlgebra
    haveI : IsScalarTower ((Spec (CommRingCat.of R)).presheaf.stalk (f.base (h.base x)))
        (X.presheaf.stalk (h.base x)) (X.presheaf.stalk x) := .of_algebraMap_eq' rfl
    letI := Ideal.Quotient.algebraQuotientOfLEComap
      (p := (IsLocalRing.maximalIdeal
        ((Spec (CommRingCat.of R)).presheaf.stalk (f.base (h.base x)))).map
        (f.stalkMap (h.base x)).hom)
      (P := (IsLocalRing.maximalIdeal
        ((Spec (CommRingCat.of R)).presheaf.stalk (f.base (h.base x)))).map
        ((h.stalkMap x).hom.comp (f.stalkMap (h.base x)).hom))
      (by rw [← Ideal.map_le_iff_le_comap, Ideal.map_map]; exact le_rfl)
    Module.Flat ((X.presheaf.stalk (h.base x)) ⧸
        (IsLocalRing.maximalIdeal
          ((Spec (CommRingCat.of R)).presheaf.stalk (f.base (h.base x)))).map
          (f.stalkMap (h.base x)).hom)
      ((X.presheaf.stalk x) ⧸
        (IsLocalRing.maximalIdeal
          ((Spec (CommRingCat.of R)).presheaf.stalk (f.base (h.base x)))).map
          ((h.stalkMap x).hom.comp (f.stalkMap (h.base x)).hom)) := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_flat_stalkQuotient_of_forall_flat_schemeFibreEndo.solution
end
namespace FermatProofs.S_GoodReductionJacobian_RelativeGroupLaw_flat_schemeNsmul_of_fibrewiseFlat

open CategoryTheory AlgebraicGeometry CategoryTheory.Limits NeronModelInfra GoodReductionJacobian

set_option maxHeartbeats 6400000 in
theorem solution
    {R : Type} [CommRing R] [IsNoetherianRing R]
    {J : Scheme.{0}} {f : J ⟶ Spec (CommRingCat.of R)} (L : RelativeGroupLaw R f)
    (hJ : AbelianSchemePropertyBundle R f) (n : ℕ) (hn : 0 < n)
    (exists_place_above₆ : ∀ s, Flat (schemeFibreEndo f (L.schemeNsmul n) (L.schemeNsmul_over n) s)) :
    Flat (L.schemeNsmul n) := by
  have : Smooth f := hJ.smooth
  have : IsProper f := hJ.proper
  have : IsSeparated f := inferInstance
  have : IsLocallyNoetherian J := LocallyOfFiniteType.isLocallyNoetherian f
  have : Flat (L.schemeNsmul n ≫ f) := by rw [L.schemeNsmul_over n]; infer_instance
  refine Flat.of_stalkMap (L.schemeNsmul n) (fun x => ?_)
  let := (f.stalkMap ((L.schemeNsmul n).base x)).hom.toAlgebra
  let := ((L.schemeNsmul n).stalkMap x).hom.toAlgebra
  let := (((L.schemeNsmul n).stalkMap x).hom.comp
    (f.stalkMap ((L.schemeNsmul n).base x)).hom).toAlgebra
  have : IsScalarTower ((Spec (CommRingCat.of R)).presheaf.stalk
        (f.base ((L.schemeNsmul n).base x)))
      (J.presheaf.stalk ((L.schemeNsmul n).base x)) (J.presheaf.stalk x) :=
    .of_algebraMap_eq' rfl
  have : IsLocalHom (algebraMap ((Spec (CommRingCat.of R)).presheaf.stalk
      (f.base ((L.schemeNsmul n).base x))) (J.presheaf.stalk ((L.schemeNsmul n).base x))) :=
    inferInstanceAs (IsLocalHom (f.stalkMap ((L.schemeNsmul n).base x)).hom)
  have : IsLocalHom (algebraMap (J.presheaf.stalk ((L.schemeNsmul n).base x))
      (J.presheaf.stalk x)) :=
    inferInstanceAs (IsLocalHom ((L.schemeNsmul n).stalkMap x).hom)
  let := Ideal.Quotient.algebraQuotientOfLEComap
    (p := (IsLocalRing.maximalIdeal ((Spec (CommRingCat.of R)).presheaf.stalk
      (f.base ((L.schemeNsmul n).base x)))).map
      (f.stalkMap ((L.schemeNsmul n).base x)).hom)
    (P := (IsLocalRing.maximalIdeal ((Spec (CommRingCat.of R)).presheaf.stalk
      (f.base ((L.schemeNsmul n).base x)))).map
      (((L.schemeNsmul n).stalkMap x).hom.comp (f.stalkMap ((L.schemeNsmul n).base x)).hom))
    (by rw [← Ideal.map_le_iff_le_comap, Ideal.map_map]; exact le_rfl)
  have heq : ((L.schemeNsmul n).stalkMap x).hom.comp
        (f.stalkMap ((L.schemeNsmul n).base x)).hom
      = ((L.schemeNsmul n ≫ f).stalkMap x).hom := by rw [Scheme.Hom.stalkMap_comp]; rfl
  have hflat : (((L.schemeNsmul n).stalkMap x).hom.comp
      (f.stalkMap ((L.schemeNsmul n).base x)).hom).Flat :=
    heq ▸ Flat.stalkMap (L.schemeNsmul n ≫ f) x
  exact RingHom.flat_algebraMap_iff.mpr
    (IsLocalRing.flat_of_isScalarTower_of_flat_of_flat_quotient_maximalIdeal_map
      (RingHom.flat_algebraMap_iff.mp hflat)
      (AlgebraicGeometry.flat_stalkQuotient_of_forall_flat_schemeFibreEndo
        f (L.schemeNsmul n) (L.schemeNsmul_over n) x exists_place_above₆))
end S_GoodReductionJacobian_RelativeGroupLaw_flat_schemeNsmul_of_fibrewiseFlat
end FermatProofs
section

open CategoryTheory AlgebraicGeometry NeronModelInfra GoodReductionJacobian
set_option maxHeartbeats 800000 in

theorem GoodReductionJacobian.RelativeGroupLaw.flat_schemeNsmul_of_fibrewiseFlat
    {R : Type} [CommRing R] [IsNoetherianRing R]
    {J : Scheme.{0}} {f : J ⟶ Spec (CommRingCat.of R)} (L : RelativeGroupLaw R f)
    (hJ : AbelianSchemePropertyBundle R f) (n : ℕ) (hn : 0 < n)
    (exists_place_above₆ : ∀ s, Flat (schemeFibreEndo f (L.schemeNsmul n) (L.schemeNsmul_over n) s)) :
    Flat (L.schemeNsmul n) := by p2m_exact_reverting @_root_.FermatProofs.S_GoodReductionJacobian_RelativeGroupLaw_flat_schemeNsmul_of_fibrewiseFlat.solution
end
namespace FermatProofs.S_GoodReductionJacobian_RelativeGroupLaw_flat_schemeFibreEndo_schemeNsmul

set_option maxHeartbeats 3200000

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian

namespace FibreEndoPullback

theorem isPullback_schemeFibreEndo {S X : Scheme.{u}} (f : X ⟶ S) (h : X ⟶ X)
    (hcomm : h ≫ f = f) (s : S) :
    IsPullback (schemeFibreEndo f h hcomm s)
      (pullback.fst f (S.fromSpecResidueField s))
      (pullback.fst f (S.fromSpecResidueField s)) h := by
  have hright : IsPullback (pullback.snd f (S.fromSpecResidueField s))
      (pullback.fst f (S.fromSpecResidueField s)) (S.fromSpecResidueField s) f :=
    (IsPullback.of_hasPullback f (S.fromSpecResidueField s)).flip
  have norms_le_uniformBound : IsPullback (schemeFibreEndo f h hcomm s ≫ pullback.snd f (S.fromSpecResidueField s))
      (pullback.fst f (S.fromSpecResidueField s)) (S.fromSpecResidueField s) (h ≫ f) := by
    rw [schemeFibreEndo_snd, hcomm]
    exact hright
  exact IsPullback.of_right norms_le_uniformBound (schemeFibreEndo_fst f h hcomm s) hright

end FibreEndoPullback

theorem solution
    {R : Type} [CommRing R] [IsNoetherianRing R]
    {J : Scheme.{0}} {f : J ⟶ Spec (CommRingCat.of R)} (L : RelativeGroupLaw R f)
    (hJ : AbelianSchemePropertyBundle R f) (n : ℕ) (hn : 0 < n)
    (hfin : IsFinite (L.schemeNsmul n)) (s : Spec (CommRingCat.of R)) :
    Flat (schemeFibreEndo f (L.schemeNsmul n) (L.schemeNsmul_over n) s) := by
  rw [← RelativeGroupLaw.fibre_schemeNsmul_eq_schemeFibreEndo L s n]
  have hJs : AbelianSchemePropertyBundle (RelativeGroupLaw.baseResidueField s)
      (RelativeGroupLaw.fibreStr f s) :=
    GoodReductionJacobian.abelianSchemePropertyBundle_fibreStr hJ s
  have hfin_s : IsFinite ((L.fibre s).schemeNsmul n) := by
    rw [RelativeGroupLaw.fibre_schemeNsmul_eq_schemeFibreEndo L s n]
    exact MorphismProperty.of_isPullback
      (FibreEndoPullback.isPullback_schemeFibreEndo f (L.schemeNsmul n) (L.schemeNsmul_over n) s).flip hfin
  exact RelativeGroupLaw.flat_schemeNsmul_of_isFinite_of_field (L.fibre s) hJs n hn hfin_s
end S_GoodReductionJacobian_RelativeGroupLaw_flat_schemeFibreEndo_schemeNsmul
end FermatProofs
section

open CategoryTheory AlgebraicGeometry NeronModelInfra GoodReductionJacobian
set_option maxHeartbeats 800000 in

theorem GoodReductionJacobian.RelativeGroupLaw.flat_schemeFibreEndo_schemeNsmul
    {R : Type} [CommRing R] [IsNoetherianRing R]
    {J : Scheme.{0}} {f : J ⟶ Spec (CommRingCat.of R)} (L : RelativeGroupLaw R f)
    (hJ : AbelianSchemePropertyBundle R f) (n : ℕ) (hn : 0 < n)
    (hfin : IsFinite (L.schemeNsmul n)) (s : Spec (CommRingCat.of R)) :
    Flat (schemeFibreEndo f (L.schemeNsmul n) (L.schemeNsmul_over n) s) := by p2m_exact_reverting @_root_.FermatProofs.S_GoodReductionJacobian_RelativeGroupLaw_flat_schemeFibreEndo_schemeNsmul.solution
end
namespace FermatProofs.S_GoodReductionJacobian_RelativeGroupLaw_flat_schemeNsmul_of_isFinite

open CategoryTheory AlgebraicGeometry NeronModelInfra GoodReductionJacobian

set_option maxHeartbeats 3200000 in
theorem solution
    {R : Type} [CommRing R] [IsNoetherianRing R]
    {J : Scheme.{0}} {f : J ⟶ Spec (CommRingCat.of R)} (L : RelativeGroupLaw R f)
    (hJ : AbelianSchemePropertyBundle R f)
    (hcomm : ∀ {T : Scheme.{0}} (t : T ⟶ Spec (CommRingCat.of R)) (x y : SchemeHomOver t f),
      L.mul t x y = L.mul t y x)
    (n : ℕ) (hn : 0 < n) (hfin : IsFinite (L.schemeNsmul n)) :
    Flat (L.schemeNsmul n) := by
  exact L.flat_schemeNsmul_of_fibrewiseFlat hJ n hn
    (fun s => L.flat_schemeFibreEndo_schemeNsmul hJ n hn hfin s)
end S_GoodReductionJacobian_RelativeGroupLaw_flat_schemeNsmul_of_isFinite
end FermatProofs
section

open CategoryTheory AlgebraicGeometry NeronModelInfra GoodReductionJacobian
set_option maxHeartbeats 800000 in

theorem GoodReductionJacobian.RelativeGroupLaw.flat_schemeNsmul_of_isFinite
    {R : Type} [CommRing R] [IsNoetherianRing R]
    {J : Scheme.{0}} {f : J ⟶ Spec (CommRingCat.of R)} (L : RelativeGroupLaw R f)
    (hJ : AbelianSchemePropertyBundle R f)
    (hcomm : ∀ {T : Scheme.{0}} (t : T ⟶ Spec (CommRingCat.of R)) (x y : SchemeHomOver t f),
      L.mul t x y = L.mul t y x)
    (n : ℕ) (hn : 0 < n) (hfin : IsFinite (L.schemeNsmul n)) :
    Flat (L.schemeNsmul n) := by p2m_exact_reverting @_root_.FermatProofs.S_GoodReductionJacobian_RelativeGroupLaw_flat_schemeNsmul_of_isFinite.solution
end
namespace FermatProofs.S_GoodReductionJacobian_RelativeGroupLaw_isFinite_and_flat_schemeNsmul

open CategoryTheory AlgebraicGeometry NeronModelInfra GoodReductionJacobian

set_option maxHeartbeats 3200000 in
theorem solution
    {R : Type} [CommRing R] [IsNoetherianRing R]
    {J : Scheme.{0}} {f : J ⟶ Spec (CommRingCat.of R)} (L : RelativeGroupLaw R f)
    (hJ : AbelianSchemePropertyBundle R f)
    (hcomm : ∀ {T : Scheme.{0}} (t : T ⟶ Spec (CommRingCat.of R)) (x y : SchemeHomOver t f),
      L.mul t x y = L.mul t y x)
    (n : ℕ) (hn : 0 < n) :
    IsFinite (L.schemeNsmul n) ∧ Flat (L.schemeNsmul n) := by

  have hfP : IsProper f := hJ.proper
  have : IsProper (L.schemeNsmul n ≫ f) := by
    rw [L.schemeNsmul_over n]; infer_instance
  have hP : IsProper (L.schemeNsmul n) := IsProper.of_comp (L.schemeNsmul n) f

  have hLQF : LocallyQuasiFinite (L.schemeNsmul n) :=
    L.locallyQuasiFinite_schemeNsmul hJ hcomm n hn

  have hFin : IsFinite (L.schemeNsmul n) :=
    IsFinite.of_isProper_of_locallyQuasiFinite (L.schemeNsmul n)

  exact ⟨hFin, L.flat_schemeNsmul_of_isFinite hJ hcomm n hn hFin⟩
end S_GoodReductionJacobian_RelativeGroupLaw_isFinite_and_flat_schemeNsmul
end FermatProofs
section

open CategoryTheory AlgebraicGeometry NeronModelInfra GoodReductionJacobian
set_option maxHeartbeats 800000 in

theorem GoodReductionJacobian.RelativeGroupLaw.isFinite_and_flat_schemeNsmul
    {R : Type} [CommRing R] [IsNoetherianRing R]
    {J : Scheme.{0}} {f : J ⟶ Spec (CommRingCat.of R)} (L : RelativeGroupLaw R f)
    (hJ : AbelianSchemePropertyBundle R f)
    (hcomm : ∀ {T : Scheme.{0}} (t : T ⟶ Spec (CommRingCat.of R)) (x y : SchemeHomOver t f),
      L.mul t x y = L.mul t y x)
    (n : ℕ) (hn : 0 < n) :
    IsFinite (L.schemeNsmul n) ∧ Flat (L.schemeNsmul n) := by p2m_exact_reverting @_root_.FermatProofs.S_GoodReductionJacobian_RelativeGroupLaw_isFinite_and_flat_schemeNsmul.solution
end
