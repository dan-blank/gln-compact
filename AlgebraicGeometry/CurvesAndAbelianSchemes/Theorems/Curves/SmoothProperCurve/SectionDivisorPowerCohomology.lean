import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Curves.RelativePicard.SectionTwistFibreCohomology
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.TwoAffineOpenCover.CohomologyFieldExtension
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Curves.RelativePicard.FibreCohomologyPullback
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.InvertibleIdealSheaves.KernelPowerPullback
namespace FermatProofs.S_AlgebraicGeometry_RelPicard_subsingleton_H1_and_finrank_H0_fibre_tensor_sectionTwist_of_fibrewiseAlgEquivZero


universe u

p2m_open "CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.RelPicard NeronModelInfra CategoryTheory.MonoidalCategory GoodReductionJacobian AlgebraicCurve"

theorem solution
    (R : Type u) [CommRing R] {C : Scheme.{u}} (c : C ⟶ Spec (CommRingCat.of R))
    [IsProper c] [SmoothOfRelativeDimension 1 c] [GeometricallyIntegral c]
    (ε : SchemeHomOver (𝟙 (Spec (CommRingCat.of R))) c)
    (g : ℕ)
    (hg : ∀ (k : Type u) [Field k] [IsAlgClosed k] (s : Spec (CommRingCat.of k) ⟶ Spec (CommRingCat.of R))
      (L : Type u) [Field L] [Algebra k L] (M : CurveModel k L) (e : M.C ≅ pullback c s)
      (_ : e.hom ≫ pullback.snd c s = M.toBase) (Kc : Divisor k L) (g' : ℕ),
      (∀ D : Divisor k L, (ell D : ℤ) - ell (Kc - D) = Divisor.degree D + 1 - g') → g' = g)
    {T : Scheme.{u}} {t : T ⟶ Spec (CommRingCat.of R)} (M : RigidifiedLineBundle c ε t)
    (hM : FibrewiseAlgEquivZero M)
    (r : ℕ) (hr : 2 * g ≤ r + 1) :
    ∀ (k : Type u) [Field k] (s : Spec (CommRingCat.of k) ⟶ T)
      (𝒲 : (pullback (pullback.snd c t) s).TwoAffineOpenCover),
      Subsingleton (𝒲.sectionsOf (fibreAt c t s) (fibreModule c t s (M.L ⊗ sectionTwist c ε t r))).H1 ∧
        Module.finrank k (𝒲.sectionsOf (fibreAt c t s) (fibreModule c t s (M.L ⊗ sectionTwist c ε t r))).H0 =
          r + 1 - g := by
  intro k _ s 𝒲

  have hsec : rigSection c t ε ≫ pullback.snd c t = 𝟙 _ := pullback.lift_snd _ _ _
  have : MorphismProperty.IsStableUnderBaseChange (@SmoothOfRelativeDimension 1) :=
    smoothOfRelativeDimension_isStableUnderBaseChange 1
  have : SmoothOfRelativeDimension 1 (pullback.snd c t) :=
    MorphismProperty.pullback_snd (P := @SmoothOfRelativeDimension 1) c t inferInstance
  have hI : (sectionIdeal c ε t).IsInvertible :=
    Scheme.Hom.isInvertible_ker_of_comp_eq_id (rigSection c t ε) hsec
  have hpow : ∀ n : ℕ, ((sectionIdeal c ε t) ^ n).IsInvertible := fun n => by
    induction n with
    | zero => rw [pow_zero, Scheme.IdealSheafData.one_eq_top]; exact Scheme.IdealSheafData.isInvertible_top
    | succ n ih => rw [pow_succ]; exact ih.mul hI
  have hF : Scheme.Modules.IsInvertible (M.L ⊗ sectionTwist c ε t r) :=
    M.isInvertible.tensor (hpow r).isInvertible_invModule
  set F := M.L ⊗ sectionTwist c ε t r with hFdef

  let kb := AlgebraicClosure k
  obtain ⟨hH0, hH1⟩ :=
    Scheme.TwoAffineOpenCover.finrank_H0_sectionsOf_baseChange_eq_and_subsingleton_H1_iff
      (fibreAt c t s) 𝒲 (fibreModule c t s F) (hF.pullback _).exists_trivialization kb

  let sb : Spec (CommRingCat.of kb) ⟶ T := Scheme.TwoAffineOpenCover.specMap k kb ≫ s
  let φ : pullback (fibreAt c t s) (Scheme.TwoAffineOpenCover.specMap k kb) ≅
      pullback (pullback.snd c t) sb :=
    pullbackLeftPullbackSndIso (pullback.snd c t) s (Scheme.TwoAffineOpenCover.specMap k kb)
  have hφsnd : φ.inv ≫ pullback.snd (fibreAt c t s) (Scheme.TwoAffineOpenCover.specMap k kb) =
      fibreAt c t sb := by
    rw [Iso.inv_comp_eq]
    exact (pullbackLeftPullbackSndIso_hom_snd _ _ _).symm
  have hφfst : φ.inv ≫ (pullback.fst (fibreAt c t s) (Scheme.TwoAffineOpenCover.specMap k kb) ≫
      pullback.fst (pullback.snd c t) s) = pullback.fst (pullback.snd c t) sb := by
    rw [Iso.inv_comp_eq]
    exact (pullbackLeftPullbackSndIso_hom_fst _ _ _).symm

  let e : fibreModule c t sb F ≅ (Scheme.Modules.pullback φ.symm.hom).obj
      ((Scheme.Modules.pullback (pullback.fst (fibreAt c t s) (Scheme.TwoAffineOpenCover.specMap k kb))).obj
        (fibreModule c t s F)) :=
    ((Scheme.Modules.pullback φ.inv).mapIso ((Scheme.Modules.pullbackComp _ _).app F) ≪≫
      (Scheme.Modules.pullbackComp _ _).app F ≪≫ (Scheme.Modules.pullbackCongr hφfst).app F).symm
  obtain ⟨𝒱, -, -, ⟨eH0⟩, ⟨eH1⟩⟩ :=
    Scheme.TwoAffineOpenCover.exists_linearEquiv_sectionsOf_of_iso (fibreAt c t sb)
      (pullback.snd (fibreAt c t s) (Scheme.TwoAffineOpenCover.specMap k kb)) φ.symm hφsnd
      (𝒲.pullback (fibreAt c t s) kb) _ _ e

  obtain ⟨h1, h0⟩ :=
    RelPicard.subsingleton_H1_and_finrank_H0_fibre_tensor_sectionTwist_of_fibrewiseAlgEquivZero_of_isAlgClosed
      R c ε g hg M hM r hr kb sb 𝒱
  refine ⟨?_, ?_⟩
  · have : Subsingleton ((𝒲.pullback (fibreAt c t s) kb).sectionsOf
        (pullback.snd (fibreAt c t s) (Scheme.TwoAffineOpenCover.specMap k kb))
        ((Scheme.Modules.pullback (pullback.fst (fibreAt c t s)
          (Scheme.TwoAffineOpenCover.specMap k kb))).obj (fibreModule c t s F))).H1 :=
      eH1.symm.toEquiv.subsingleton
    exact hH1.1 inferInstance
  · rw [← hH0, ← eH0.finrank_eq, h0]
end S_AlgebraicGeometry_RelPicard_subsingleton_H1_and_finrank_H0_fibre_tensor_sectionTwist_of_fibrewiseAlgEquivZero
end FermatProofs
section


universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.RelPicard NeronModelInfra MonoidalCategory
  AlgebraicCurve

theorem AlgebraicGeometry.RelPicard.subsingleton_H1_and_finrank_H0_fibre_tensor_sectionTwist_of_fibrewiseAlgEquivZero
    (R : Type u) [CommRing R] {C : Scheme.{u}} (c : C ⟶ Spec (CommRingCat.of R))
    [IsProper c] [SmoothOfRelativeDimension 1 c] [GeometricallyIntegral c]
    (ε : SchemeHomOver (𝟙 (Spec (CommRingCat.of R))) c)
    (g : ℕ)
    (hg : ∀ (k : Type u) [Field k] [IsAlgClosed k] (s : Spec (CommRingCat.of k) ⟶ Spec (CommRingCat.of R))
      (L : Type u) [Field L] [Algebra k L] (M : CurveModel k L) (e : M.C ≅ pullback c s)
      (_ : e.hom ≫ pullback.snd c s = M.toBase) (Kc : Divisor k L) (g' : ℕ),
      (∀ D : Divisor k L, (ell D : ℤ) - ell (Kc - D) = Divisor.degree D + 1 - g') → g' = g)
    {T : Scheme.{u}} {t : T ⟶ Spec (CommRingCat.of R)} (M : RigidifiedLineBundle c ε t)
    (hM : FibrewiseAlgEquivZero M)
    (r : ℕ) (hr : 2 * g ≤ r + 1) :
    ∀ (k : Type u) [Field k] (s : Spec (CommRingCat.of k) ⟶ T)
      (𝒲 : (pullback (pullback.snd c t) s).TwoAffineOpenCover),
      Subsingleton (𝒲.sectionsOf (fibreAt c t s) (fibreModule c t s (M.L ⊗ sectionTwist c ε t r))).H1 ∧
        Module.finrank k (𝒲.sectionsOf (fibreAt c t s) (fibreModule c t s (M.L ⊗ sectionTwist c ε t r))).H0 =
          r + 1 - g := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_RelPicard_subsingleton_H1_and_finrank_H0_fibre_tensor_sectionTwist_of_fibrewiseAlgEquivZero.solution
end
namespace FermatProofs.S_AlgebraicGeometry_SmoothProperCurve_subsingleton_H1_and_finrank_H0_sectionsOf_pullback_invModule_pow_ker


universe u

p2m_open "CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.RelPicard NeronModelInfra CategoryTheory.MonoidalCategory AlgebraicCurve"

theorem solution
    (R : Type u) [CommRing R] {C : Scheme.{u}} (c : C ⟶ Spec (CommRingCat.of R))
    [IsProper c] [SmoothOfRelativeDimension 1 c] [GeometricallyIntegral c]
    (ε : SchemeHomOver (𝟙 (Spec (CommRingCat.of R))) c)
    (g : ℕ)
    (hg : ∀ (k : Type u) [Field k] [IsAlgClosed k] (s : Spec (CommRingCat.of k) ⟶ Spec (CommRingCat.of R))
      (L : Type u) [Field L] [Algebra k L] (M : CurveModel k L) (e : M.C ≅ pullback c s)
      (_ : e.hom ≫ pullback.snd c s = M.toBase) (Kc : Divisor k L) (g' : ℕ),
      (∀ D : Divisor k L, (ell D : ℤ) - ell (Kc - D) = Divisor.degree D + 1 - g') → g' = g)
    (m : ℕ) (hm : 2 * g ≤ m + 1) (𝒱 : C.TwoAffineOpenCover)
    (K : Type u) [Field K] [Algebra R K] :
    Subsingleton ((𝒱.pullback c K).sectionsOf (pullback.snd c (Scheme.TwoAffineOpenCover.specMap R K))
        ((Scheme.Modules.pullback (pullback.fst c (Scheme.TwoAffineOpenCover.specMap R K))).obj
          ((ε.1.ker ^ m).invModule))).H1 ∧
      Module.finrank K ((𝒱.pullback c K).sectionsOf (pullback.snd c (Scheme.TwoAffineOpenCover.specMap R K))
        ((Scheme.Modules.pullback (pullback.fst c (Scheme.TwoAffineOpenCover.specMap R K))).obj
          ((ε.1.ker ^ m).invModule))).H0 = m + 1 - g := by

  let S : Scheme.{u} := Spec (CommRingCat.of R)
  let sK : Spec (CommRingCat.of K) ⟶ S := Scheme.TwoAffineOpenCover.specMap R K
  let ψ : SchemeHomOver sK (𝟙 S) := ⟨sK, Category.comp_id _⟩
  let g' : pullback c sK ⟶ pullback c (𝟙 S) := baseChangeSnd c ψ
  let π : pullback c (𝟙 S) ⟶ C := pullback.fst c (𝟙 S)
  have hg'π : g' ≫ π = pullback.fst c sK := by
    simp only [g', π, baseChangeSnd, pullback.lift_fst, Category.comp_id]
  have hg'snd : g' ≫ pullback.snd c (𝟙 S) = pullback.snd c sK ≫ sK := by
    simp only [g', baseChangeSnd, pullback.lift_snd]
    rfl

  have hcart : IsPullback g' (pullback.snd c sK) (pullback.snd c (𝟙 S)) sK := by
    refine IsPullback.of_right ?_ hg'snd (IsPullback.of_hasPullback c (𝟙 S))
    rw [hg'π, Category.comp_id]
    exact IsPullback.of_hasPullback c sK

  have hεc : ε.1 ≫ c = 𝟙 S := ε.2
  have : IsClosedImmersion (ε.1 ≫ c) := by rw [hεc]; infer_instance
  have : IsClosedImmersion ε.1 := IsClosedImmersion.of_comp ε.1 c
  have hI : ε.1.ker.IsInvertible := Scheme.Hom.isInvertible_ker_of_comp_eq_id ε.1 hεc
  have := smoothOfRelativeDimension_isStableUnderBaseChange 1
  have : SmoothOfRelativeDimension 1 (pullback.snd c (𝟙 S)) :=
    MorphismProperty.pullback_snd (P := @SmoothOfRelativeDimension 1) _ _ inferInstance
  have hσ : rigSection c (𝟙 S) ε ≫ pullback.snd c (𝟙 S) = 𝟙 S := by
    simp only [rigSection, pullback.lift_snd]
  have hI' : (rigSection c (𝟙 S) ε).ker.IsInvertible :=
    Scheme.Hom.isInvertible_ker_of_comp_eq_id (rigSection c (𝟙 S) ε) hσ
  have hσπ : rigSection c (𝟙 S) ε ≫ π = ε.1 := by
    simp only [rigSection, π, pullback.lift_fst, Category.id_comp]

  obtain ⟨eπ⟩ := (Scheme.Hom.nonempty_pullback_ker_pow_invModule_iso_of_isIso π ε.1
    (rigSection c (𝟙 S) ε) hσπ hI hI' m).1

  let N : C.Modules := (ε.1.ker ^ m).invModule
  let M : (pullback c (𝟙 S)).Modules :=
    (RigidifiedLineBundle.unit (c := c) (ε := ε) (𝟙 S)).L ⊗ sectionTwist c ε (𝟙 S) m
  have eS : (Scheme.Modules.pullback π).obj N ≅ M :=
    eπ ≪≫ (λ_ (sectionTwist c ε (𝟙 S) m)).symm
  have e : (Scheme.Modules.pullback (pullback.fst c sK)).obj N ≅ (Scheme.Modules.pullback g').obj M :=
    (Scheme.Modules.pullbackCongr hg'π.symm).app N ≪≫ ((Scheme.Modules.pullbackComp g' π).app N).symm ≪≫
      (Scheme.Modules.pullback g').mapIso eS

  obtain ⟨𝒲, ⟨eH0⟩, ⟨eH1⟩⟩ :=
    RelPicard.exists_twoAffineOpenCover_fibre_linearEquiv_sectionsOf_of_isPullback c (𝟙 S) M sK
      (pullback.snd c sK) g' hcart ((Scheme.Modules.pullback (pullback.fst c sK)).obj N) e (𝒱.pullback c K)

  obtain ⟨h1, h0⟩ :=
    RelPicard.subsingleton_H1_and_finrank_H0_fibre_tensor_sectionTwist_of_fibrewiseAlgEquivZero
      R c ε g hg (RigidifiedLineBundle.unit (c := c) (ε := ε) (𝟙 S)) (fibrewiseAlgEquivZero_unit (𝟙 S)) m hm K sK 𝒲
  have := h1
  exact ⟨eH1.toEquiv.subsingleton, eH0.finrank_eq.trans h0⟩
end S_AlgebraicGeometry_SmoothProperCurve_subsingleton_H1_and_finrank_H0_sectionsOf_pullback_invModule_pow_ker
end FermatProofs
section


universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra open AlgebraicCurve hiding genus

theorem AlgebraicGeometry.SmoothProperCurve.subsingleton_H1_and_finrank_H0_sectionsOf_pullback_invModule_pow_ker
    (R : Type u) [CommRing R] {C : Scheme.{u}} (c : C ⟶ Spec (CommRingCat.of R))
    [IsProper c] [SmoothOfRelativeDimension 1 c] [GeometricallyIntegral c]
    (ε : SchemeHomOver (𝟙 (Spec (CommRingCat.of R))) c)
    (g : ℕ)
    (hg : ∀ (k : Type u) [Field k] [IsAlgClosed k] (s : Spec (CommRingCat.of k) ⟶ Spec (CommRingCat.of R))
      (L : Type u) [Field L] [Algebra k L] (M : CurveModel k L) (e : M.C ≅ pullback c s)
      (_ : e.hom ≫ pullback.snd c s = M.toBase) (Kc : Divisor k L) (g' : ℕ),
      (∀ D : Divisor k L, (ell D : ℤ) - ell (Kc - D) = Divisor.degree D + 1 - g') → g' = g)
    (m : ℕ) (hm : 2 * g ≤ m + 1) (𝒱 : C.TwoAffineOpenCover)
    (K : Type u) [Field K] [Algebra R K] :
    Subsingleton ((𝒱.pullback c K).sectionsOf (pullback.snd c (Scheme.TwoAffineOpenCover.specMap R K))
        ((Scheme.Modules.pullback (pullback.fst c (Scheme.TwoAffineOpenCover.specMap R K))).obj
          ((ε.1.ker ^ m).invModule))).H1 ∧
      Module.finrank K ((𝒱.pullback c K).sectionsOf (pullback.snd c (Scheme.TwoAffineOpenCover.specMap R K))
        ((Scheme.Modules.pullback (pullback.fst c (Scheme.TwoAffineOpenCover.specMap R K))).obj
          ((ε.1.ker ^ m).invModule))).H0 = m + 1 - g := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_SmoothProperCurve_subsingleton_H1_and_finrank_H0_sectionsOf_pullback_invModule_pow_ker.solution
end
