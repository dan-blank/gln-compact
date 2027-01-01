import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.ProjPresentation.PointsWithSameVanishing
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.RationalPoints.DenseOverAlgebraicallyClosed
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.RelativeGroupLaw.JacobianTranslationMul
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.ProjectiveEmbedding.SectionsSeparatePoints
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.ProjPresentation.SeparatesPointsAndTangents
namespace FermatProofs.S_AlgebraicGeometry_Polarisation_exists_hom_forall_pullbackSection_eq_zero_iff_exists_pullbackSection_translate_eq_zero_of_finComb_eq_one


p2m_open "CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry NeronModelInfra GoodReductionJacobian AlgebraicGeometry.Polarisation"

theorem solution
    (k : Type) [Field k] [IsAlgClosed k] {A : Scheme.{0}} (f : A ⟶ Spec (CommRingCat.of k))
    (L : RelativeGroupLaw k f) (hc : L.IsCommutative) (hA : AbelianSchemePropertyBundle k f)
    (𝓜 : A.Modules) (h𝓜 : Scheme.Modules.IsInvertible 𝓜)
    {m : ℕ} (c : Fin m → ℕ) (p : Fin m → SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) f)
    (hsum : L.finComb (𝟙 (Spec (CommRingCat.of k))) p c = L.one (𝟙 (Spec (CommRingCat.of k))))
    (θ : ∀ i : Fin m, (𝟙_ A.Modules ⟶ 𝓜.tensorPow (c i)))
    (𝓝 : A.Modules) (e : 𝓝 ≅ 𝓜.tensorPow (∑ i, c i)) :
    ∃ s : 𝟙_ A.Modules ⟶ 𝓝, ∀ (z : Spec (CommRingCat.of k) ⟶ A), z ≫ f = 𝟙 _ →
      (Scheme.Modules.pullbackSection z s = 0 ↔
        ∃ i : Fin m, Scheme.Modules.pullbackSection (z ≫ L.translate (p i)) (θ i) = 0) := by
  obtain ⟨s, hs, -⟩ :=
    AlgebraicGeometry.Polarisation.exists_hom_forall_pullbackSection_eq_zero_iff_and_forall_dualNumber_of_finComb_eq_one
      k f L hc hA 𝓜 h𝓜 c p hsum θ 𝓝 e
  exact ⟨s, hs⟩
end S_AlgebraicGeometry_Polarisation_exists_hom_forall_pullbackSection_eq_zero_iff_exists_pullbackSection_translate_eq_zero_of_finComb_eq_one
end FermatProofs
section


open CategoryTheory CategoryTheory.Limits MonoidalCategory AlgebraicGeometry NeronModelInfra GoodReductionJacobian
  AlgebraicGeometry.Polarisation

theorem AlgebraicGeometry.Polarisation.exists_hom_forall_pullbackSection_eq_zero_iff_exists_pullbackSection_translate_eq_zero_of_finComb_eq_one
    (k : Type) [Field k] [IsAlgClosed k] {A : Scheme.{0}} (f : A ⟶ Spec (CommRingCat.of k))
    (L : RelativeGroupLaw k f) (hc : L.IsCommutative) (hA : AbelianSchemePropertyBundle k f)
    (𝓜 : A.Modules) (h𝓜 : Scheme.Modules.IsInvertible 𝓜)
    {m : ℕ} (c : Fin m → ℕ) (p : Fin m → SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) f)
    (hsum : L.finComb (𝟙 (Spec (CommRingCat.of k))) p c = L.one (𝟙 (Spec (CommRingCat.of k))))
    (θ : ∀ i : Fin m, (𝟙_ A.Modules ⟶ 𝓜.tensorPow (c i)))
    (𝓝 : A.Modules) (e : 𝓝 ≅ 𝓜.tensorPow (∑ i, c i)) :
    ∃ s : 𝟙_ A.Modules ⟶ 𝓝, ∀ (z : Spec (CommRingCat.of k) ⟶ A), z ≫ f = 𝟙 _ →
      (Scheme.Modules.pullbackSection z s = 0 ↔
        ∃ i : Fin m, Scheme.Modules.pullbackSection (z ≫ L.translate (p i)) (θ i) = 0) := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_Polarisation_exists_hom_forall_pullbackSection_eq_zero_iff_exists_pullbackSection_translate_eq_zero_of_finComb_eq_one.solution
end
namespace FermatProofs.S_AlgebraicGeometry_Polarisation_mul_comp_toProj_eq_mul_comp_toProj_of_forall_pullbackSection_eq_zero_imp_of_ne_zero


p2m_open "CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry NeronModelInfra GoodReductionJacobian"

attribute [local instance] MvPolynomial.gradedAlgebra

namespace TranslateSectionPullback

universe u

variable {R : Type u} [CommRing R] {A : Scheme.{u}} {f : A ⟶ Spec (CommRingCat.of R)}

theorem comp_translate (L : RelativeGroupLaw R f)
    (z x : SchemeHomOver (𝟙 (Spec (CommRingCat.of R))) f) :
    z.1 ≫ L.translate x = (L.mul (𝟙 (Spec (CommRingCat.of R))) z x).1 := by
  let xf : SchemeHomOver f f := ⟨f ≫ x.1, by rw [Category.assoc, x.2, Category.comp_id]⟩
  have h := L.mul_natural f (𝟙 _) z.1 z.2 RelativeGroupLaw.idPoint xf
  have h1 : GoodReductionJacobian.schemeHomOverComp z.1 z.2 (RelativeGroupLaw.idPoint (f := f)) = z :=
    Subtype.ext (Category.comp_id _)
  have h2 : GoodReductionJacobian.schemeHomOverComp z.1 z.2 xf = x :=
    Subtype.ext (by simp only [GoodReductionJacobian.schemeHomOverComp_coe, xf, ← Category.assoc, z.2, Category.id_comp])
  have h' := congrArg Subtype.val h
  rw [h1, h2, GoodReductionJacobian.schemeHomOverComp_coe] at h'
  unfold RelativeGroupLaw.translate
  exact h'

theorem pullbackSection_comp_iso_eq_zero_iff {X X' : Scheme.{u}} (F : X' ⟶ X) {M M' : X.Modules}
    (θ : 𝟙_ X.Modules ⟶ M) (φ : M ≅ M') :
    Scheme.Modules.pullbackSection F (θ ≫ φ.hom) = 0 ↔ Scheme.Modules.pullbackSection F θ = 0 := by
  have hc : Scheme.Modules.pullbackSection F (θ ≫ φ.hom) =
      Scheme.Modules.pullbackSection F θ ≫ (Scheme.Modules.pullback F).map φ.hom := by
    rw [Scheme.Modules.pullbackSection_def, Scheme.Modules.pullbackSection_def]
    erw [Functor.map_comp]
    exact (Category.assoc _ _ _).symm
  rw [hc]
  constructor
  · intro h
    exact zero_of_comp_mono _ h
  · intro h
    rw [h, zero_comp]

end TranslateSectionPullback

abbrev TranslateSectionPullback.expo (j m : ℕ) : Fin (m + 1 + 1) → ℕ := Fin.cons j (fun _ => 1)

theorem solution
    (k : Type) [Field k] [IsAlgClosed k] {A : Scheme.{0}} (f : A ⟶ Spec (CommRingCat.of k))
    (L : RelativeGroupLaw k f) (hc : L.IsCommutative) (hA : AbelianSchemePropertyBundle k f)
    (𝓛₀ : A.Modules) (h𝓛₀ : Scheme.Modules.IsInvertible 𝓛₀)
    (j n : ℕ) (hjn : j + 1 ≤ n) (𝓝 : A.Modules) (e : 𝓝 ≅ 𝓛₀.tensorPow n)
    {N : ℕ} (𝔓 : Scheme.Modules.ProjPresentation (𝓛₀.tensorPow j) f N)
    (a b : SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) f)
    (H : ∀ s : 𝟙_ A.Modules ⟶ 𝓝,
      Scheme.Modules.pullbackSection a.1 s = 0 → Scheme.Modules.pullbackSection b.1 s = 0)
    (θ : 𝟙_ A.Modules ⟶ 𝓛₀) (x u : SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) f)
    (hu : Scheme.Modules.pullbackSection
      (letI := L.pointGroup (𝟙 (Spec (CommRingCat.of k))); b * u).1 θ ≠ 0)
    (hx : Scheme.Modules.pullbackSection
      (letI := L.pointGroup (𝟙 (Spec (CommRingCat.of k))); b * (x ^ j)⁻¹ * (u ^ (n - j - 1))⁻¹).1 θ ≠ 0) :
    (letI := L.pointGroup (𝟙 (Spec (CommRingCat.of k))); a * x).1 ≫ 𝔓.toProj =
      (letI := L.pointGroup (𝟙 (Spec (CommRingCat.of k))); b * x).1 ≫ 𝔓.toProj := by
  let grp : Group (SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) f) := L.pointGroup (𝟙 (Spec (CommRingCat.of k)))

  refine AlgebraicGeometry.Scheme.Modules.ProjPresentation.comp_toProj_eq_of_forall_pullbackSection_eq_zero_imp
    k f (𝓛₀.tensorPow j) 𝔓 (a * x).1 (b * x).1 (a * x).2 (b * x).2 ?_
  intro η hη

  set m : ℕ := n - j - 1 with hm
  let y : SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) f := (x ^ j)⁻¹ * (u ^ m)⁻¹
  let c : Fin (m + 1 + 1) → ℕ := TranslateSectionPullback.expo j m
  let p : Fin (m + 1 + 1) → SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) f := Fin.cons x (Fin.cons y (fun _ => u))
  let θ' : 𝟙_ A.Modules ⟶ 𝓛₀.tensorPow 1 := θ ≫ (Scheme.Modules.tensorPowOneIso 𝓛₀).inv
  let θs : ∀ i : Fin (m + 1 + 1), (𝟙_ A.Modules ⟶ 𝓛₀.tensorPow (c i)) :=
    Fin.cons (α := fun i => 𝟙_ A.Modules ⟶ 𝓛₀.tensorPow (c i)) η (fun _ => θ')

  have hsumc : (∑ i, c i) = n := by
    simp only [c, TranslateSectionPullback.expo, Fin.sum_cons, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
    omega

  have hcomb : L.finComb (𝟙 (Spec (CommRingCat.of k))) p c = L.one (𝟙 (Spec (CommRingCat.of k))) := by
    show (List.ofFn fun i => p i ^ c i).prod = (1 : SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) f)
    rw [List.ofFn_succ, List.prod_cons, List.ofFn_succ, List.prod_cons]
    simp only [p, c, TranslateSectionPullback.expo, Fin.cons_zero, Fin.cons_succ, pow_one, List.ofFn_const, List.prod_replicate]
    simp only [y]
    group
  obtain ⟨s, hs⟩ :=
    AlgebraicGeometry.Polarisation.exists_hom_forall_pullbackSection_eq_zero_iff_exists_pullbackSection_translate_eq_zero_of_finComb_eq_one
      k f L hc hA 𝓛₀ h𝓛₀ c p hcomb θs 𝓝 (e ≪≫ eqToIso (by rw [hsumc]))

  have key : ∀ z w : SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) f, z.1 ≫ L.translate w = (z * w).1 :=
    fun z w => TranslateSectionPullback.comp_translate L z w
  have ha : Scheme.Modules.pullbackSection a.1 s = 0 := by
    refine (hs a.1 a.2).mpr ⟨0, ?_⟩
    show Scheme.Modules.pullbackSection (a.1 ≫ L.translate x) η = 0
    rw [key a x]
    exact hη
  have hb := (hs b.1 b.2).mp (H s ha)
  obtain ⟨i, hi⟩ := hb

  cases i using Fin.cases with
  | zero =>
      change Scheme.Modules.pullbackSection (b.1 ≫ L.translate x) η = 0 at hi
      rw [key b x] at hi
      exact hi
  | succ i =>
      exfalso
      cases i using Fin.cases with
      | zero =>
          change Scheme.Modules.pullbackSection (b.1 ≫ L.translate y) θ' = 0 at hi
          rw [key b y] at hi
          have hi' := (TranslateSectionPullback.pullbackSection_comp_iso_eq_zero_iff _ θ (Scheme.Modules.tensorPowOneIso 𝓛₀).symm).mp hi
          apply hx
          have hby : b * (x ^ j)⁻¹ * (u ^ (n - j - 1))⁻¹ = b * y := by
            simp only [y, hm, mul_assoc]
          rw [hby]
          exact hi'
      | succ i =>
          change Scheme.Modules.pullbackSection (b.1 ≫ L.translate u) θ' = 0 at hi
          rw [key b u] at hi
          exact hu ((TranslateSectionPullback.pullbackSection_comp_iso_eq_zero_iff _ θ (Scheme.Modules.tensorPowOneIso 𝓛₀).symm).mp hi)
end S_AlgebraicGeometry_Polarisation_mul_comp_toProj_eq_mul_comp_toProj_of_forall_pullbackSection_eq_zero_imp_of_ne_zero
end FermatProofs
section


open CategoryTheory CategoryTheory.Limits MonoidalCategory AlgebraicGeometry NeronModelInfra GoodReductionJacobian

attribute [local instance] MvPolynomial.gradedAlgebra

theorem AlgebraicGeometry.Polarisation.mul_comp_toProj_eq_mul_comp_toProj_of_forall_pullbackSection_eq_zero_imp_of_ne_zero
    (k : Type) [Field k] [IsAlgClosed k] {A : Scheme.{0}} (f : A ⟶ Spec (CommRingCat.of k))
    (L : RelativeGroupLaw k f) (hc : L.IsCommutative) (hA : AbelianSchemePropertyBundle k f)
    (𝓛₀ : A.Modules) (h𝓛₀ : Scheme.Modules.IsInvertible 𝓛₀)
    (j n : ℕ) (hjn : j + 1 ≤ n) (𝓝 : A.Modules) (e : 𝓝 ≅ 𝓛₀.tensorPow n)
    {N : ℕ} (𝔓 : Scheme.Modules.ProjPresentation (𝓛₀.tensorPow j) f N)
    (a b : SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) f)
    (H : ∀ s : 𝟙_ A.Modules ⟶ 𝓝,
      Scheme.Modules.pullbackSection a.1 s = 0 → Scheme.Modules.pullbackSection b.1 s = 0)
    (θ : 𝟙_ A.Modules ⟶ 𝓛₀) (x u : SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) f)
    (hu : Scheme.Modules.pullbackSection
      (letI := L.pointGroup (𝟙 (Spec (CommRingCat.of k))); b * u).1 θ ≠ 0)
    (hx : Scheme.Modules.pullbackSection
      (letI := L.pointGroup (𝟙 (Spec (CommRingCat.of k))); b * (x ^ j)⁻¹ * (u ^ (n - j - 1))⁻¹).1 θ ≠ 0) :
    (letI := L.pointGroup (𝟙 (Spec (CommRingCat.of k))); a * x).1 ≫ 𝔓.toProj =
      (letI := L.pointGroup (𝟙 (Spec (CommRingCat.of k))); b * x).1 ≫ 𝔓.toProj := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_Polarisation_mul_comp_toProj_eq_mul_comp_toProj_of_forall_pullbackSection_eq_zero_imp_of_ne_zero.solution
end
namespace FermatProofs.S_AlgebraicGeometry_Scheme_Hom_eq_of_forall_comp_eq_of_dense_of_isAlgClosed


open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u

theorem solution
    (k : Type u) [Field k] [IsAlgClosed k] {X Y S : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of k))
    [IsReduced X] [LocallyOfFiniteType f]
    (F G : X ⟶ Y) (i : Y ⟶ S) [IsSeparated i] (hFG : F ≫ i = G ≫ i)
    (U : X.Opens) (hU : Dense (U : Set ↥X))
    (h : ∀ y : Spec (CommRingCat.of k) ⟶ X, y ≫ f = 𝟙 _ → y.base (IsLocalRing.closedPoint k) ∈ U →
      y ≫ F = y ≫ G) :
    F = G := by
  have hP := AlgebraicGeometry.dense_setOf_exists_section_of_isAlgClosed f
  have hD : Dense ((U : Set ↥X) ∩ {x : ↥X | ∃ s : Spec (.of k) ⟶ X, s ≫ f = 𝟙 _ ∧ s (IsLocalRing.closedPoint k) = x}) :=
    hU.inter_of_isOpen_left hP U.isOpen
  suffices IsDominant (equalizer.ι F G) from
    ext_of_isDominant_of_isSeparated i hFG (equalizer.ι F G) (equalizer.condition _ _)
  refine ⟨.mono (fun x hx => ?_) hD⟩
  obtain ⟨hxU, y, hy, hyx⟩ := hx
  have hyU : y.base (IsLocalRing.closedPoint k) ∈ U := by rw [← hyx] at hxU; exact hxU
  refine ⟨equalizer.lift y (h y hy hyU) (IsLocalRing.closedPoint k), ?_⟩
  rw [← Scheme.Hom.comp_apply, equalizer.lift_ι]
  exact hyx
end S_AlgebraicGeometry_Scheme_Hom_eq_of_forall_comp_eq_of_dense_of_isAlgClosed
end FermatProofs
section


p2m_open "CategoryTheory CategoryTheory.Limits AlgebraicGeometry~dense_setOf_exists_section_of_isAlgClosed"

universe u

theorem AlgebraicGeometry.Scheme.Hom.eq_of_forall_comp_eq_of_dense_of_isAlgClosed
    (k : Type u) [Field k] [IsAlgClosed k] {X Y S : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of k))
    [IsReduced X] [LocallyOfFiniteType f]
    (F G : X ⟶ Y) (i : Y ⟶ S) [IsSeparated i] (hFG : F ≫ i = G ≫ i)
    (U : X.Opens) (hU : Dense (U : Set ↥X))
    (h : ∀ y : Spec (CommRingCat.of k) ⟶ X, y ≫ f = 𝟙 _ → y.base (IsLocalRing.closedPoint k) ∈ U →
      y ≫ F = y ≫ G) :
    F = G := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_Scheme_Hom_eq_of_forall_comp_eq_of_dense_of_isAlgClosed.solution
end
namespace FermatProofs.S_GoodReductionJacobian_RelativeGroupLaw_mulRight_id_eq_fst_comp_translate


open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian

universe u

namespace PointCompTranslate

variable {R : Type u} [CommRing R] {A : Scheme.{u}} {f : A ⟶ Spec (CommRingCat.of R)}

theorem comp_translate (L : RelativeGroupLaw R f) {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R))
    (z : SchemeHomOver t f) (x : SchemeHomOver (𝟙 (Spec (CommRingCat.of R))) f) :
    z.1 ≫ L.translate x = (L.mul t z (GoodReductionJacobian.schemeHomOverComp t (Category.comp_id t) x)).1 := by
  let xf : SchemeHomOver f f := ⟨f ≫ x.1, by rw [Category.assoc, x.2, Category.comp_id]⟩
  have h := L.mul_natural f t z.1 z.2 RelativeGroupLaw.idPoint xf
  have h1 : GoodReductionJacobian.schemeHomOverComp z.1 z.2 (RelativeGroupLaw.idPoint (f := f)) = z :=
    Subtype.ext (Category.comp_id _)
  have h2 : GoodReductionJacobian.schemeHomOverComp z.1 z.2 xf =
      GoodReductionJacobian.schemeHomOverComp t (Category.comp_id t) x :=
    Subtype.ext (by simp only [GoodReductionJacobian.schemeHomOverComp_coe, xf, ← Category.assoc, z.2])
  have h' := congrArg Subtype.val h
  rw [h1, h2, GoodReductionJacobian.schemeHomOverComp_coe] at h'
  unfold RelativeGroupLaw.translate
  exact h'

end PointCompTranslate

theorem solution
    {R : Type u} [CommRing R] {A : Scheme.{u}} {f : A ⟶ Spec (CommRingCat.of R)}
    (L : RelativeGroupLaw R f) (x : SchemeHomOver (𝟙 (Spec (CommRingCat.of R))) f) :
    L.mulRight (𝟙 (Spec (CommRingCat.of R))) x = pullback.fst f (𝟙 (Spec (CommRingCat.of R))) ≫ L.translate x := by
  have hR := PointCompTranslate.comp_translate L (pullback.snd f (𝟙 (Spec (CommRingCat.of R))) ≫ 𝟙 _) (L.fstPoint (𝟙 _)) x
  rw [RelativeGroupLaw.fstPoint_coe] at hR
  rw [hR]
  unfold RelativeGroupLaw.mulRight
  congr 2
end S_GoodReductionJacobian_RelativeGroupLaw_mulRight_id_eq_fst_comp_translate
end FermatProofs
section


open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian

universe u

theorem GoodReductionJacobian.RelativeGroupLaw.mulRight_id_eq_fst_comp_translate
    {R : Type u} [CommRing R] {A : Scheme.{u}} {f : A ⟶ Spec (CommRingCat.of R)}
    (L : RelativeGroupLaw R f) (x : SchemeHomOver (𝟙 (Spec (CommRingCat.of R))) f) :
    L.mulRight (𝟙 (Spec (CommRingCat.of R))) x = pullback.fst f (𝟙 (Spec (CommRingCat.of R))) ≫ L.translate x := by p2m_exact_reverting @_root_.FermatProofs.S_GoodReductionJacobian_RelativeGroupLaw_mulRight_id_eq_fst_comp_translate.solution
end
namespace FermatProofs.S_AlgebraicGeometry_Polarisation_isInStabilizer_tensorPow_mul_inv_of_forall_pullbackSection_eq_zero_imp


p2m_open "CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry NeronModelInfra~schemeHomOverComp GoodReductionJacobian AlgebraicGeometry.Polarisation"

attribute [local instance] MvPolynomial.gradedAlgebra

theorem solution
    (k : Type) [Field k] [IsAlgClosed k] {A : Scheme.{0}} (f : A ⟶ Spec (CommRingCat.of k))
    (L : RelativeGroupLaw k f) (hc : L.IsCommutative) (hA : AbelianSchemePropertyBundle k f)
    (𝓛₀ : A.Modules) (h𝓛₀ : Scheme.Modules.IsInvertible 𝓛₀)
    (hpos : letI : Algebra k Γ(A, ⊤) := ((Scheme.ΓSpecIso (.of k)).inv ≫ f.appLE ⊤ ⊤ le_top).hom.toAlgebra
      letI : Module k Γ(𝓛₀, ⊤) := Module.compHom _ (algebraMap k Γ(A, ⊤))
      0 < Module.finrank k Γ(𝓛₀, ⊤))
    (j n : ℕ) (hj : 2 ≤ j) (hjn : j + 1 ≤ n) (𝓝 : A.Modules) (e : 𝓝 ≅ 𝓛₀.tensorPow n)
    (a b : SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) f)
    (H : ∀ s : 𝟙_ A.Modules ⟶ 𝓝,
      Scheme.Modules.pullbackSection a.1 s = 0 → Scheme.Modules.pullbackSection b.1 s = 0) :
    L.IsInStabilizer (𝓛₀.tensorPow j) (𝟙 (Spec (CommRingCat.of k)))
      (letI := L.pointGroup (𝟙 (Spec (CommRingCat.of k))); b * a⁻¹) := by
  let grp : Group (SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) f) := L.pointGroup (𝟙 (Spec (CommRingCat.of k)))
  have : IsIntegral A := hA.isIntegral_of_field
  have : IsProper f := hA.proper

  obtain ⟨θ, u₀, hu₀f, hθ⟩ :=
    AlgebraicGeometry.Scheme.Modules.IsInvertible.exists_pullbackSection_ne_zero_of_finrank_pos k f 𝓛₀ h𝓛₀ hpos

  obtain ⟨N₀, σ, V, hV, hfr⟩ :=
    AlgebraicGeometry.Polarisation.exists_isFrameOn_iSup_eq_top_of_iso_tensorPow_of_finrank_pos
      k f L hc hA 𝓛₀ h𝓛₀ hpos j hj (𝓛₀.tensorPow j) (Iso.refl _)
  have hInv : Scheme.Modules.IsInvertible (𝓛₀.tensorPow j) := h𝓛₀.tensorPow_monoidalV2 j
  have hfin := AlgebraicGeometry.Scheme.Modules.IsInvertible.finite_sections_of_isProper k f (𝓛₀.tensorPow j) hInv
  have hne : Nonempty A := by
    obtain ⟨x, -⟩ := (hA.connectedFibres ⟨⊥, Ideal.isPrime_bot⟩).nonempty
    exact ⟨x⟩
  obtain ⟨N, 𝔓, -⟩ :=
    AlgebraicGeometry.Scheme.Modules.exists_projPresentation_isSectionBasis_of_finite_sections_of_forall_exists_isFrameOn
      k f hne (𝓛₀.tensorPow j) hInv hfin (fun x => by
        have hx : x ∈ (iSup V : A.Opens) := by rw [hV]; trivial
        obtain ⟨i, hi⟩ := TopologicalSpace.Opens.mem_iSup.mp hx
        exact ⟨σ i, V i, hi, hfr i⟩)

  let u₀' : SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) f := ⟨u₀, hu₀f⟩
  let u : SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) f := b⁻¹ * u₀'
  have hbu : b * u = u₀' := mul_inv_cancel_left b u₀'

  have hZ : IsClosed ((Scheme.Modules.zeroSchemeIdeal θ).support : Set ↥A) :=
    (Scheme.Modules.zeroSchemeIdeal θ).support.isClosed
  have hu₀Z : u₀'.1.base (IsLocalRing.closedPoint k) ∉ ((Scheme.Modules.zeroSchemeIdeal θ).support : Set ↥A) :=
    fun h => hθ ((h𝓛₀.pullbackSection_eq_zero_iff_mem_support_monoidalV2 θ u₀).mpr h)
  obtain ⟨U, hUd, hUx⟩ :=
    GoodReductionJacobian.AbelianSchemePropertyBundle.exists_opens_dense_forall_mul_pow_inv_mul_pow_inv_notMem
      k f L hc hA _ hZ u₀' hu₀Z b u j (n - j - 1) (by omega)

  have hagree : ∀ x : SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) f,
      x.1.base (IsLocalRing.closedPoint k) ∈ U → (a * x).1 ≫ 𝔓.toProj = (b * x).1 ≫ 𝔓.toProj := by
    intro x hxU
    refine AlgebraicGeometry.Polarisation.mul_comp_toProj_eq_mul_comp_toProj_of_forall_pullbackSection_eq_zero_imp_of_ne_zero
      k f L hc hA 𝓛₀ h𝓛₀ j n hjn 𝓝 e 𝔓 a b H θ x u ?_ ?_
    · rw [hbu]; exact hθ
    · exact fun h0 => hUx x hxU ((h𝓛₀.pullbackSection_eq_zero_iff_mem_support_monoidalV2 θ _).mp h0)

  have : IsSeparated (ProjSpace.π k N) := by unfold ProjSpace.π; infer_instance
  have hFG : L.translate a ≫ 𝔓.toProj = L.translate b ≫ 𝔓.toProj := by
    refine AlgebraicGeometry.Scheme.Hom.eq_of_forall_comp_eq_of_dense_of_isAlgClosed k f
      (L.translate a ≫ 𝔓.toProj) (L.translate b ≫ 𝔓.toProj) (ProjSpace.π k N) ?_ U hUd ?_
    · simp only [Category.assoc, 𝔓.toProj_π, RelativeGroupLaw.translate_over]
    · intro y hy hyU
      have key : ∀ c : SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) f, y ≫ L.translate c = (c * ⟨y, hy⟩).1 := by
        intro c
        have h1 := L.comp_translate_eq_mul (𝟙 (Spec (CommRingCat.of k))) ⟨y, hy⟩ c
        have h2 : schemeHomOverComp (𝟙 (Spec (CommRingCat.of k))) (Category.comp_id _) c = c :=
          Subtype.ext (Category.id_comp _)
        rw [h2] at h1
        rw [h1]
        exact congrArg Subtype.val (hc.mul_comm _ _ _)
      rw [← Category.assoc, ← Category.assoc, key a, key b]
      exact hagree ⟨y, hy⟩ hyU

  have hTc : L.translate (b * a⁻¹) ≫ 𝔓.toProj = 𝔓.toProj := by
    have hcomm : b * a⁻¹ = a⁻¹ * b := hc.mul_comm _ _ _
    have hcancel : L.translate a⁻¹ ≫ L.translate a = 𝟙 A := by
      rw [← L.translate_mul]
      have : a⁻¹ * a = 1 := inv_mul_cancel a
      exact (congrArg L.translate this).trans L.translate_one
    rw [hcomm, show a⁻¹ * b = L.mul _ a⁻¹ b from rfl, L.translate_mul, Category.assoc, ← hFG, ← Category.assoc,
      hcancel, Category.id_comp]

  have hm : L.mulRight (𝟙 (Spec (CommRingCat.of k))) (b * a⁻¹) ≫ 𝔓.toProj =
      pullback.fst f (𝟙 (Spec (CommRingCat.of k))) ≫ 𝔓.toProj := by
    rw [L.mulRight_id_eq_fst_comp_translate, Category.assoc, hTc]
  obtain ⟨iso⟩ :=
    AlgebraicGeometry.Scheme.Modules.ProjPresentation.nonempty_pullback_iso_pullback_of_comp_toProj_eq 𝔓 _ _ hm
  exact Scheme.Modules.LocallyIsoOver.of_iso _ iso
end S_AlgebraicGeometry_Polarisation_isInStabilizer_tensorPow_mul_inv_of_forall_pullbackSection_eq_zero_imp
end FermatProofs
section


open CategoryTheory CategoryTheory.Limits MonoidalCategory AlgebraicGeometry NeronModelInfra GoodReductionJacobian

theorem AlgebraicGeometry.Polarisation.isInStabilizer_tensorPow_mul_inv_of_forall_pullbackSection_eq_zero_imp
    (k : Type) [Field k] [IsAlgClosed k] {A : Scheme.{0}} (f : A ⟶ Spec (CommRingCat.of k))
    (L : RelativeGroupLaw k f) (hc : L.IsCommutative) (hA : AbelianSchemePropertyBundle k f)
    (𝓛₀ : A.Modules) (h𝓛₀ : Scheme.Modules.IsInvertible 𝓛₀)
    (hpos : letI : Algebra k Γ(A, ⊤) := ((Scheme.ΓSpecIso (.of k)).inv ≫ f.appLE ⊤ ⊤ le_top).hom.toAlgebra
      letI : Module k Γ(𝓛₀, ⊤) := Module.compHom _ (algebraMap k Γ(A, ⊤))
      0 < Module.finrank k Γ(𝓛₀, ⊤))
    (j n : ℕ) (hj : 2 ≤ j) (hjn : j + 1 ≤ n) (𝓝 : A.Modules) (e : 𝓝 ≅ 𝓛₀.tensorPow n)
    (a b : SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) f)
    (H : ∀ s : 𝟙_ A.Modules ⟶ 𝓝,
      Scheme.Modules.pullbackSection a.1 s = 0 → Scheme.Modules.pullbackSection b.1 s = 0) :
    L.IsInStabilizer (𝓛₀.tensorPow j) (𝟙 (Spec (CommRingCat.of k)))
      (letI := L.pointGroup (𝟙 (Spec (CommRingCat.of k))); b * a⁻¹) := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_Polarisation_isInStabilizer_tensorPow_mul_inv_of_forall_pullbackSection_eq_zero_imp.solution
end
namespace FermatProofs.S_AlgebraicGeometry_Polarisation_kernelPts_eq_singleton_one_of_kernelTrivial


p2m_open "CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry NeronModelInfra GoodReductionJacobian AlgebraicGeometry.Polarisation"

universe u

namespace TrivialKernelPoints

theorem mul_coe_congr {S : Type u} [CommRing S] {A T : Scheme.{u}} {f : A ⟶ Spec (CommRingCat.of S)}
    (L : RelativeGroupLaw S f) {t₁ t₂ : T ⟶ Spec (CommRingCat.of S)} (ht : t₁ = t₂)
    {P₁ Q₁ : SchemeHomOver t₁ f} {P₂ Q₂ : SchemeHomOver t₂ f} (hP : P₁.1 = P₂.1) (hQ : Q₁.1 = Q₂.1) :
    (L.mul t₁ P₁ Q₁).1 = (L.mul t₂ P₂ Q₂).1 := by
  subst ht
  rw [Subtype.ext hP, Subtype.ext hQ]

noncomputable def pullbackTensor₃ {X Y : Scheme.{u}} (φ : X ⟶ Y) (A B C : Y.Modules) :
    (Scheme.Modules.pullback φ).obj (A ⊗ (B ⊗ C)) ≅
      (Scheme.Modules.pullback φ).obj A ⊗ ((Scheme.Modules.pullback φ).obj B ⊗ (Scheme.Modules.pullback φ).obj C) :=
  Scheme.Modules.pullbackTensorObjIso φ A (B ⊗ C) ≪≫
    whiskerLeftIso _ (Scheme.Modules.pullbackTensorObjIso φ B C)

noncomputable def pbComp {X Y Z : Scheme.{u}} (ψ : X ⟶ Y) (φ : Y ⟶ Z) (M : Z.Modules) :
    (Scheme.Modules.pullback ψ).obj ((Scheme.Modules.pullback φ).obj M) ≅ (Scheme.Modules.pullback (ψ ≫ φ)).obj M :=
  (Scheme.Modules.pullbackComp ψ φ).app M

end TrivialKernelPoints

open TrivialKernelPoints

theorem solution
    {S : Type u} [CommRing S] {A : Scheme.{u}} (f : A ⟶ Spec (CommRingCat.of S)) (L : RelativeGroupLaw S f)
    (𝓛₀ : A.Modules) (h𝓛₀ : Scheme.Modules.IsInvertible 𝓛₀) (hK : KernelTrivial f L 𝓛₀) :
    kernelPts f L 𝓛₀ = {L.one (𝟙 (Spec (CommRingCat.of S)))} := by
  ext x
  simp only [Set.mem_singleton_iff]
  constructor
  swap
  · rintro rfl; exact L.isInStabilizer_one 𝓛₀ (𝟙 _)
  intro hx
  apply hK S (𝟙 _) x
  change Scheme.Modules.LocallyIsoOver (pullback.snd f (𝟙 _))
    ((Scheme.Modules.pullback (L.mulRight (𝟙 _) x)).obj 𝓛₀)
    ((Scheme.Modules.pullback (pullback.fst f (𝟙 _))).obj 𝓛₀) at hx

  have E1 : sliceAt f x ≫ addMor f L = L.mulRight (𝟙 (Spec (CommRingCat.of S))) x := by
    have lhs : sliceAt f x ≫ addMor f L =
        (L.mul (sliceAt f x ≫ (pullback.fst f f ≫ f))
          (GoodReductionJacobian.schemeHomOverComp (sliceAt f x) rfl ⟨pullback.fst f f, rfl⟩)
          (GoodReductionJacobian.schemeHomOverComp (sliceAt f x) rfl ⟨pullback.snd f f, pullback.condition.symm⟩)).1 := by
      rw [← L.mul_natural]
      simp only [GoodReductionJacobian.schemeHomOverComp_coe, addMor]
    rw [lhs]
    change _ = (L.mul _ _ _).1
    apply mul_coe_congr L
    · simp only [sliceAt, pullback.lift_fst_assoc]; exact pullback.condition
    · simp only [GoodReductionJacobian.schemeHomOverComp_coe, sliceAt, pullback.lift_fst, RelativeGroupLaw.fstPoint_coe]
    · simp only [GoodReductionJacobian.schemeHomOverComp_coe, sliceAt, pullback.lift_snd, RelativeGroupLaw.sndPoint_coe]
  have E2 : sliceAt f x ≫ pullback.fst f f = pullback.fst f (𝟙 _) := by simp only [sliceAt, pullback.lift_fst]
  have E3 : sliceAt f x ≫ pullback.snd f f = pullback.snd f (𝟙 _) ≫ x.1 := by simp only [sliceAt, pullback.lift_snd]

  obtain ⟨edual⟩ := h𝓛₀.pullback_dual_monoidalV2 x.1
  have Ψ : (Scheme.Modules.pullback (sliceAt f x)).obj (mumfordBundle f L 𝓛₀) ≅
      (Scheme.Modules.pullback (L.mulRight (𝟙 _) x)).obj 𝓛₀ ⊗
        ((Scheme.Modules.pullback (pullback.fst f (𝟙 _))).obj (Scheme.Modules.dual 𝓛₀) ⊗
          (Scheme.Modules.pullback (pullback.snd f (𝟙 _))).obj
            ((Scheme.Modules.pullback x.1).obj (Scheme.Modules.dual 𝓛₀))) :=
    pullbackTensor₃ _ _ _ _ ≪≫
      tensorIso (pbComp _ _ _ ≪≫ (Scheme.Modules.pullbackCongr E1).app 𝓛₀)
        (tensorIso (pbComp _ _ _ ≪≫ (Scheme.Modules.pullbackCongr E2).app _)
          (pbComp _ _ _ ≪≫ (Scheme.Modules.pullbackCongr E3).app _ ≪≫ (pbComp _ _ _).symm))

  obtain ⟨hdual, ⟨eLL⟩⟩ := h𝓛₀.dual_monoidalV2
  have hN := hdual.pullback x.1
  intro s
  obtain ⟨U, hsU, ⟨eU⟩⟩ := hx s
  obtain ⟨V, hsV, ⟨eV⟩⟩ := hN.1 s
  refine ⟨U ⊓ V, ⟨hsU, hsV⟩, ⟨?_⟩⟩

  have hW : pullback.snd f (𝟙 (Spec (CommRingCat.of S))) ⁻¹ᵁ (U ⊓ V) ≤
      pullback.snd f (𝟙 (Spec (CommRingCat.of S))) ⁻¹ᵁ V := fun _ h => h.2
  have hρ := Scheme.Hom.resLE_comp_ι (pullback.snd f (𝟙 (Spec (CommRingCat.of S)))) hW
  have e₃ : (Scheme.Modules.pullback (pullback.snd f (𝟙 (Spec (CommRingCat.of S))) ⁻¹ᵁ (U ⊓ V)).ι).obj
      ((Scheme.Modules.pullback (pullback.snd f (𝟙 _))).obj ((Scheme.Modules.pullback x.1).obj (Scheme.Modules.dual 𝓛₀))) ≅
      𝟙_ _ :=
    pbComp _ _ _ ≪≫ (Scheme.Modules.pullbackCongr hρ.symm).app _ ≪≫ (pbComp _ _ _).symm ≪≫
      (Scheme.Modules.pullback _).mapIso eV ≪≫ Scheme.Modules.pullbackTensorUnitObjIso _

  have e₁ := Scheme.Modules.LocallyIsoOver.restrict (inf_le_left : U ⊓ V ≤ U) eU

  refine (Scheme.Modules.pullback _).mapIso Ψ ≪≫ pullbackTensor₃ _ _ _ _ ≪≫
    tensorIso e₁ (tensorIso (Iso.refl _) e₃) ≪≫ ?_
  refine whiskerLeftIso _ (ρ_ _) ≪≫ (Scheme.Modules.pullbackTensorObjIso _ _ _).symm ≪≫
    (Scheme.Modules.pullback _).mapIso ((Scheme.Modules.pullbackTensorObjIso _ _ _).symm ≪≫
      (Scheme.Modules.pullback _).mapIso eLL ≪≫ Scheme.Modules.pullbackTensorUnitObjIso _) ≪≫
    Scheme.Modules.pullbackTensorUnitObjIso _ ≪≫ (Scheme.Modules.pullbackTensorUnitObjIso _).symm
end S_AlgebraicGeometry_Polarisation_kernelPts_eq_singleton_one_of_kernelTrivial
end FermatProofs
section


open CategoryTheory CategoryTheory.Limits MonoidalCategory AlgebraicGeometry NeronModelInfra GoodReductionJacobian
  AlgebraicGeometry.Polarisation

universe u

theorem AlgebraicGeometry.Polarisation.kernelPts_eq_singleton_one_of_kernelTrivial
    {S : Type u} [CommRing S] {A : Scheme.{u}} (f : A ⟶ Spec (CommRingCat.of S)) (L : RelativeGroupLaw S f)
    (𝓛₀ : A.Modules) (h𝓛₀ : Scheme.Modules.IsInvertible 𝓛₀) (hK : KernelTrivial f L 𝓛₀) :
    kernelPts f L 𝓛₀ = {L.one (𝟙 (Spec (CommRingCat.of S)))} := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_Polarisation_kernelPts_eq_singleton_one_of_kernelTrivial.solution
end
namespace FermatProofs.S_AlgebraicGeometry_Polarisation_exists_pullbackSection_eq_zero_and_ne_zero_of_ne_of_iso_tensorPow_of_kernelTrivial


p2m_open "CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry NeronModelInfra GoodReductionJacobian AlgebraicGeometry.Polarisation"

theorem solution
    (k : Type) [Field k] [IsAlgClosed k] {A : Scheme.{0}} (f : A ⟶ Spec (CommRingCat.of k))
    (L : RelativeGroupLaw k f) (hc : L.IsCommutative) (hA : AbelianSchemePropertyBundle k f)
    (𝓛₀ : A.Modules) (h𝓛₀ : Scheme.Modules.IsInvertible 𝓛₀) (hK : KernelTrivial f L 𝓛₀)
    (hpos : letI : Algebra k Γ(A, ⊤) := ((Scheme.ΓSpecIso (.of k)).inv ≫ f.appLE ⊤ ⊤ le_top).hom.toAlgebra
      letI : Module k Γ(𝓛₀, ⊤) := Module.compHom _ (algebraMap k Γ(A, ⊤))
      0 < Module.finrank k Γ(𝓛₀, ⊤))
    (n : ℕ) (hn : 4 ≤ n) (𝓝 : A.Modules) (e : 𝓝 ≅ 𝓛₀.tensorPow n)
    (a b : Spec (CommRingCat.of k) ⟶ A) (ha : a ≫ f = 𝟙 _) (hb : b ≫ f = 𝟙 _) (hab : a ≠ b) :
    ∃ s : 𝟙_ A.Modules ⟶ 𝓝, Scheme.Modules.pullbackSection a s = 0 ∧ Scheme.Modules.pullbackSection b s ≠ 0 := by
  by_contra H
  push Not at H
  let t₁ : Spec (CommRingCat.of k) ⟶ Spec (CommRingCat.of k) := 𝟙 _
  let a' : SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) f := ⟨a, ha⟩
  let b' : SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) f := ⟨b, hb⟩
  let : Group (SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) f) := L.pointGroup (𝟙 (Spec (CommRingCat.of k)))

  have h2 : L.IsInStabilizer (𝓛₀.tensorPow 2) (𝟙 (Spec (CommRingCat.of k))) (b' * a'⁻¹) :=
    AlgebraicGeometry.Polarisation.isInStabilizer_tensorPow_mul_inv_of_forall_pullbackSection_eq_zero_imp
      k f L hc hA 𝓛₀ h𝓛₀ hpos 2 n le_rfl (by omega) 𝓝 e a' b' H
  have h3 : L.IsInStabilizer (𝓛₀.tensorPow 3) (𝟙 (Spec (CommRingCat.of k))) (b' * a'⁻¹) :=
    AlgebraicGeometry.Polarisation.isInStabilizer_tensorPow_mul_inv_of_forall_pullbackSection_eq_zero_imp
      k f L hc hA 𝓛₀ h𝓛₀ hpos 3 n (by norm_num) (by omega) 𝓝 e a' b' H

  have k2 : L.IsInStabilizer 𝓛₀ (𝟙 (Spec (CommRingCat.of k))) ((b' * a'⁻¹) ^ 2) :=
    GoodReductionJacobian.RelativeGroupLaw.isInStabilizer_pow_of_isInStabilizer_tensorPow_of_abelianSchemePropertyBundle
      k f L hc hA 𝓛₀ h𝓛₀ 2 (𝟙 (Spec (CommRingCat.of k))) (b' * a'⁻¹) h2
  have k3 : L.IsInStabilizer 𝓛₀ (𝟙 (Spec (CommRingCat.of k))) ((b' * a'⁻¹) ^ 3) :=
    GoodReductionJacobian.RelativeGroupLaw.isInStabilizer_pow_of_isInStabilizer_tensorPow_of_abelianSchemePropertyBundle
      k f L hc hA 𝓛₀ h𝓛₀ 3 (𝟙 (Spec (CommRingCat.of k))) (b' * a'⁻¹) h3

  have hK1 := AlgebraicGeometry.Polarisation.kernelPts_eq_singleton_one_of_kernelTrivial f L 𝓛₀ h𝓛₀ hK
  have e2 : (b' * a'⁻¹) ^ 2 = 1 := by
    have hm : (b' * a'⁻¹) ^ 2 ∈ kernelPts f L 𝓛₀ := k2
    rw [hK1, Set.mem_singleton_iff] at hm
    exact hm
  have e3 : (b' * a'⁻¹) ^ 3 = 1 := by
    have hm : (b' * a'⁻¹) ^ 3 ∈ kernelPts f L 𝓛₀ := k3
    rw [hK1, Set.mem_singleton_iff] at hm
    exact hm
  have hc1 : b' * a'⁻¹ = 1 := by
    have : b' * a'⁻¹ = (b' * a'⁻¹) ^ 3 * ((b' * a'⁻¹) ^ 2)⁻¹ := by group
    rw [this, e2, e3]; group
  have hba : b' = a' := mul_inv_eq_one.mp hc1
  exact hab (congrArg Subtype.val hba).symm
end S_AlgebraicGeometry_Polarisation_exists_pullbackSection_eq_zero_and_ne_zero_of_ne_of_iso_tensorPow_of_kernelTrivial
end FermatProofs
section


open CategoryTheory CategoryTheory.Limits MonoidalCategory AlgebraicGeometry NeronModelInfra GoodReductionJacobian
  AlgebraicGeometry.Polarisation

theorem AlgebraicGeometry.Polarisation.exists_pullbackSection_eq_zero_and_ne_zero_of_ne_of_iso_tensorPow_of_kernelTrivial
    (k : Type) [Field k] [IsAlgClosed k] {A : Scheme.{0}} (f : A ⟶ Spec (CommRingCat.of k))
    (L : RelativeGroupLaw k f) (hc : L.IsCommutative) (hA : AbelianSchemePropertyBundle k f)
    (𝓛₀ : A.Modules) (h𝓛₀ : Scheme.Modules.IsInvertible 𝓛₀) (hK : KernelTrivial f L 𝓛₀)
    (hpos : letI : Algebra k Γ(A, ⊤) := ((Scheme.ΓSpecIso (.of k)).inv ≫ f.appLE ⊤ ⊤ le_top).hom.toAlgebra
      letI : Module k Γ(𝓛₀, ⊤) := Module.compHom _ (algebraMap k Γ(A, ⊤))
      0 < Module.finrank k Γ(𝓛₀, ⊤))
    (n : ℕ) (hn : 4 ≤ n) (𝓝 : A.Modules) (e : 𝓝 ≅ 𝓛₀.tensorPow n)
    (a b : Spec (CommRingCat.of k) ⟶ A) (ha : a ≫ f = 𝟙 _) (hb : b ≫ f = 𝟙 _) (hab : a ≠ b) :
    ∃ s : 𝟙_ A.Modules ⟶ 𝓝, Scheme.Modules.pullbackSection a s = 0 ∧ Scheme.Modules.pullbackSection b s ≠ 0 := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_Polarisation_exists_pullbackSection_eq_zero_and_ne_zero_of_ne_of_iso_tensorPow_of_kernelTrivial.solution
end
namespace FermatProofs.S_AlgebraicGeometry_Polarisation_ProjPresentation_eq_of_comp_toProj_eq_of_isSectionBasis_of_iso_tensorPow_of_kernelTrivial_of_four_le


p2m_open "CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry NeronModelInfra GoodReductionJacobian AlgebraicGeometry.Polarisation"

attribute [local instance] MvPolynomial.gradedAlgebra

theorem solution
    (k : Type) [Field k] [IsAlgClosed k] {A : Scheme.{0}} (f : A ⟶ Spec (CommRingCat.of k))
    (L : RelativeGroupLaw k f) (hc : L.IsCommutative) (hA : AbelianSchemePropertyBundle k f)
    (𝓛₀ : A.Modules) (h𝓛₀ : Scheme.Modules.IsInvertible 𝓛₀) (hK : KernelTrivial f L 𝓛₀)
    (hpos : letI : Algebra k Γ(A, ⊤) := ((Scheme.ΓSpecIso (.of k)).inv ≫ f.appLE ⊤ ⊤ le_top).hom.toAlgebra
      letI : Module k Γ(𝓛₀, ⊤) := Module.compHom _ (algebraMap k Γ(A, ⊤))
      0 < Module.finrank k Γ(𝓛₀, ⊤))
    (n : ℕ) (hn : 4 ≤ n) (𝓝 : A.Modules) (e : 𝓝 ≅ 𝓛₀.tensorPow n)
    {N : ℕ} (𝔓 : Scheme.Modules.ProjPresentation 𝓝 f N) (hσ : Scheme.Modules.IsSectionBasis f 𝓝 𝔓.σ)
    (P Q : Spec (CommRingCat.of (DualNumber k)) ⟶ A)
    (hP : P ≫ f = Spec.map (CommRingCat.ofHom (algebraMap k (DualNumber k))))
    (hQ : Q ≫ f = Spec.map (CommRingCat.ofHom (algebraMap k (DualNumber k))))
    (h : P ≫ 𝔓.toProj = Q ≫ 𝔓.toProj) :
    P = Q := by
  exact AlgebraicGeometry.Scheme.Modules.ProjPresentation.eq_of_comp_toProj_eq_of_isSectionBasis_of_forall_exists_pullbackSection
    k f 𝓝 𝔓 hσ
    (fun a b ha hb hab =>
      AlgebraicGeometry.Polarisation.exists_pullbackSection_eq_zero_and_ne_zero_of_ne_of_iso_tensorPow_of_kernelTrivial
        k f L hc hA 𝓛₀ h𝓛₀ hK hpos n hn 𝓝 e a b ha hb hab)
    (fun P' hP' hne =>
      AlgebraicGeometry.Polarisation.exists_pullbackSection_eq_zero_and_pullbackSection_ne_zero_of_iso_tensorPow_of_kernelTrivial
        k f L hc hA 𝓛₀ h𝓛₀ hK hpos n hn 𝓝 e P' hP' hne)
    P Q hP hQ h
end S_AlgebraicGeometry_Polarisation_ProjPresentation_eq_of_comp_toProj_eq_of_isSectionBasis_of_iso_tensorPow_of_kernelTrivial_of_four_le
end FermatProofs
section


open CategoryTheory CategoryTheory.Limits MonoidalCategory AlgebraicGeometry NeronModelInfra GoodReductionJacobian
  AlgebraicGeometry.Polarisation

attribute [local instance] MvPolynomial.gradedAlgebra

theorem AlgebraicGeometry.Polarisation.ProjPresentation.eq_of_comp_toProj_eq_of_isSectionBasis_of_iso_tensorPow_of_kernelTrivial_of_four_le
    (k : Type) [Field k] [IsAlgClosed k] {A : Scheme.{0}} (f : A ⟶ Spec (CommRingCat.of k))
    (L : RelativeGroupLaw k f) (hc : L.IsCommutative) (hA : AbelianSchemePropertyBundle k f)
    (𝓛₀ : A.Modules) (h𝓛₀ : Scheme.Modules.IsInvertible 𝓛₀) (hK : KernelTrivial f L 𝓛₀)
    (hpos : letI : Algebra k Γ(A, ⊤) := ((Scheme.ΓSpecIso (.of k)).inv ≫ f.appLE ⊤ ⊤ le_top).hom.toAlgebra
      letI : Module k Γ(𝓛₀, ⊤) := Module.compHom _ (algebraMap k Γ(A, ⊤))
      0 < Module.finrank k Γ(𝓛₀, ⊤))
    (n : ℕ) (hn : 4 ≤ n) (𝓝 : A.Modules) (e : 𝓝 ≅ 𝓛₀.tensorPow n)
    {N : ℕ} (𝔓 : Scheme.Modules.ProjPresentation 𝓝 f N) (hσ : Scheme.Modules.IsSectionBasis f 𝓝 𝔓.σ)
    (P Q : Spec (CommRingCat.of (DualNumber k)) ⟶ A)
    (hP : P ≫ f = Spec.map (CommRingCat.ofHom (algebraMap k (DualNumber k))))
    (hQ : Q ≫ f = Spec.map (CommRingCat.ofHom (algebraMap k (DualNumber k))))
    (h : P ≫ 𝔓.toProj = Q ≫ 𝔓.toProj) :
    P = Q := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_Polarisation_ProjPresentation_eq_of_comp_toProj_eq_of_isSectionBasis_of_iso_tensorPow_of_kernelTrivial_of_four_le.solution
end
