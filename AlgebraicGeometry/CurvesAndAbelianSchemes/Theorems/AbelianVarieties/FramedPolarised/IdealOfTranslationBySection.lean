import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.ModuliSpaces.HilbertScheme.HomSchemeRepresentable
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.ClosedImmersions.EqualizerOfSeparated
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.ClosedImmersions.FinitelyGeneratedIdeal
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.ProjPresentation.LinearChangeOfSections
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.ProjectiveSpace.LinearMapBaseChange
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.FramedPolarised.ReframeExists
namespace FermatProofs.S_AlgebraicGeometry_exists_scheme_represents_schemeHomOver_of_isProper_of_flat


open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian
p2m_open "CategoryTheory.MonoidalCategory"

theorem solution
    (S : Type) [CommRing S] {X Y : Scheme.{0}}
    (f : X ⟶ Spec (CommRingCat.of S)) (g : Y ⟶ Spec (CommRingCat.of S))
    [IsProper f] [Flat f] [LocallyOfFinitePresentation f]
    [IsSeparated g] [Flat g] [LocallyOfFinitePresentation g]
    (𝓛X : X.Modules) (hX₁ : Scheme.Modules.IsInvertible 𝓛X) (hX₂ : Scheme.Modules.ClosedImmersionBySections 𝓛X f)
    (𝓛Y : Y.Modules) (hY₁ : Scheme.Modules.IsInvertible 𝓛Y) (hY₂ : Scheme.Modules.ClosedImmersionBySections 𝓛Y g) :
    ∃ (H : Scheme.{0}) (πH : H ⟶ Spec (CommRingCat.of S))
      (pt : ∀ (S' : Type) [CommRing S'] (s : Spec (CommRingCat.of S') ⟶ Spec (CommRingCat.of S))
        (φ : pullback f s ⟶ Y), φ ≫ g = pullback.snd f s ≫ s → SchemeHomOver s πH),

      (∀ (S' S'' : Type) [CommRing S'] [CommRing S''] (ψ : S' →+* S'')
          (s : Spec (CommRingCat.of S') ⟶ Spec (CommRingCat.of S)) (s'' : Spec (CommRingCat.of S'') ⟶ Spec (CommRingCat.of S))
          (hs : Spec.map (CommRingCat.ofHom ψ) ≫ s = s'')
          (φ : pullback f s ⟶ Y) (hφ : φ ≫ g = pullback.snd f s ≫ s),
        (pt S'' s''
            (pullback.lift (pullback.fst f s'') (pullback.snd f s'' ≫ Spec.map (CommRingCat.ofHom ψ))
                (by rw [Category.assoc, hs]; exact pullback.condition) ≫ φ)
            (by rw [Category.assoc, hφ, ← Category.assoc, pullback.lift_snd, Category.assoc, hs])).1 =
          Spec.map (CommRingCat.ofHom ψ) ≫ (pt S' s φ hφ).1) ∧

      (∀ (S' : Type) [CommRing S'] (s : Spec (CommRingCat.of S') ⟶ Spec (CommRingCat.of S)) (x : SchemeHomOver s πH),
        ∃ (φ : pullback f s ⟶ Y) (hφ : φ ≫ g = pullback.snd f s ≫ s), pt S' s φ hφ = x) ∧

      (∀ (S' : Type) [CommRing S'] (s : Spec (CommRingCat.of S') ⟶ Spec (CommRingCat.of S))
          (φ φ' : pullback f s ⟶ Y) (hφ : φ ≫ g = pullback.snd f s ≫ s) (hφ' : φ' ≫ g = pullback.snd f s ≫ s),
        pt S' s φ hφ = pt S' s φ' hφ' → φ = φ') ∧
      IsSeparated πH ∧ LocallyOfFinitePresentation πH := by
  obtain ⟨H, πH, pt, hnat, hsurj, hinj, hsep, hlfp, _⟩ :=
    AlgebraicGeometry.exists_scheme_represents_schemeHomOver_hilbertPieces_of_isProper_of_flat
      S f g 𝓛X hX₁ hX₂ 𝓛Y hY₁ hY₂
  exact ⟨H, πH, pt, hnat, hsurj, hinj, hsep, hlfp⟩
end S_AlgebraicGeometry_exists_scheme_represents_schemeHomOver_of_isProper_of_flat
end FermatProofs
section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian

theorem AlgebraicGeometry.exists_scheme_represents_schemeHomOver_of_isProper_of_flat
    (S : Type) [CommRing S] {X Y : Scheme.{0}}
    (f : X ⟶ Spec (CommRingCat.of S)) (g : Y ⟶ Spec (CommRingCat.of S))
    [IsProper f] [Flat f] [LocallyOfFinitePresentation f]
    [IsSeparated g] [Flat g] [LocallyOfFinitePresentation g]
    (𝓛X : X.Modules) (hX₁ : Scheme.Modules.IsInvertible 𝓛X) (hX₂ : Scheme.Modules.ClosedImmersionBySections 𝓛X f)
    (𝓛Y : Y.Modules) (hY₁ : Scheme.Modules.IsInvertible 𝓛Y) (hY₂ : Scheme.Modules.ClosedImmersionBySections 𝓛Y g) :
    ∃ (H : Scheme.{0}) (πH : H ⟶ Spec (CommRingCat.of S))
      (pt : ∀ (S' : Type) [CommRing S'] (s : Spec (CommRingCat.of S') ⟶ Spec (CommRingCat.of S))
        (φ : pullback f s ⟶ Y), φ ≫ g = pullback.snd f s ≫ s → SchemeHomOver s πH),

      (∀ (S' S'' : Type) [CommRing S'] [CommRing S''] (ψ : S' →+* S'')
          (s : Spec (CommRingCat.of S') ⟶ Spec (CommRingCat.of S)) (s'' : Spec (CommRingCat.of S'') ⟶ Spec (CommRingCat.of S))
          (hs : Spec.map (CommRingCat.ofHom ψ) ≫ s = s'')
          (φ : pullback f s ⟶ Y) (hφ : φ ≫ g = pullback.snd f s ≫ s),
        (pt S'' s''
            (pullback.lift (pullback.fst f s'') (pullback.snd f s'' ≫ Spec.map (CommRingCat.ofHom ψ))
                (by rw [Category.assoc, hs]; exact pullback.condition) ≫ φ)
            (by rw [Category.assoc, hφ, ← Category.assoc, pullback.lift_snd, Category.assoc, hs])).1 =
          Spec.map (CommRingCat.ofHom ψ) ≫ (pt S' s φ hφ).1) ∧

      (∀ (S' : Type) [CommRing S'] (s : Spec (CommRingCat.of S') ⟶ Spec (CommRingCat.of S)) (x : SchemeHomOver s πH),
        ∃ (φ : pullback f s ⟶ Y) (hφ : φ ≫ g = pullback.snd f s ≫ s), pt S' s φ hφ = x) ∧

      (∀ (S' : Type) [CommRing S'] (s : Spec (CommRingCat.of S') ⟶ Spec (CommRingCat.of S))
          (φ φ' : pullback f s ⟶ Y) (hφ : φ ≫ g = pullback.snd f s ≫ s) (hφ' : φ' ≫ g = pullback.snd f s ≫ s),
        pt S' s φ hφ = pt S' s φ' hφ' → φ = φ') ∧
      IsSeparated πH ∧ LocallyOfFinitePresentation πH := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_exists_scheme_represents_schemeHomOver_of_isProper_of_flat.solution
end
namespace FermatProofs.S_AlgebraicGeometry_exists_ideal_fg_forall_pullback_fst_comp_eq_iff_map_eq_bot_of_isProper_of_flat

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian

theorem solution
    (S : Type) [CommRing S] {X Y : Scheme.{0}}
    (f : X ⟶ Spec (CommRingCat.of S)) (g : Y ⟶ Spec (CommRingCat.of S))
    [IsProper f] [Flat f] [LocallyOfFinitePresentation f]
    [IsSeparated g] [Flat g] [LocallyOfFinitePresentation g]
    (𝓛X : X.Modules) (hX₁ : Scheme.Modules.IsInvertible 𝓛X) (hX₂ : Scheme.Modules.ClosedImmersionBySections 𝓛X f)
    (𝓛Y : Y.Modules) (hY₁ : Scheme.Modules.IsInvertible 𝓛Y) (hY₂ : Scheme.Modules.ClosedImmersionBySections 𝓛Y g)
    (u v : X ⟶ Y) (hu : u ≫ g = f) (hv : v ≫ g = f) :
    ∃ J : Ideal S, J.FG ∧ ∀ (T : Type) [CommRing T] (φ : S →+* T),
      pullback.fst f (Spec.map (CommRingCat.ofHom φ)) ≫ u = pullback.fst f (Spec.map (CommRingCat.ofHom φ)) ≫ v ↔
        J.map φ = ⊥ := by
  classical
  obtain ⟨H, πH, pt, hnat, hsurj, hinj, hsep, hlfp⟩ :=
    AlgebraicGeometry.exists_scheme_represents_schemeHomOver_of_isProper_of_flat S f g 𝓛X hX₁ hX₂ 𝓛Y hY₁ hY₂
  have := hsep
  have := hlfp

  have hφ : ∀ w : X ⟶ Y, w ≫ g = f →
      (pullback.fst f (𝟙 (Spec (CommRingCat.of S))) ≫ w) ≫ g =
        pullback.snd f (𝟙 (Spec (CommRingCat.of S))) ≫ 𝟙 (Spec (CommRingCat.of S)) := by
    intro w hw; rw [Category.assoc, hw]; exact pullback.condition
  set pu := pt S (𝟙 _) (pullback.fst f (𝟙 _) ≫ u) (hφ u hu) with hpu
  set pv := pt S (𝟙 _) (pullback.fst f (𝟙 _) ≫ v) (hφ v hv) with hpv
  obtain ⟨Z, j, hjc, hjfp, hZ⟩ :=
    AlgebraicGeometry.exists_isClosedImmersion_locallyOfFinitePresentation_iff_comp_eq_of_isSeparated
      πH (𝟙 (Spec (CommRingCat.of S))) pu.1 pv.1 pu.2 pv.2
  have := hjc
  have : LocallyOfFinitePresentation j := hjfp inferInstance
  obtain ⟨J, hJfg, hJ⟩ := AlgebraicGeometry.IsClosedImmersion.exists_ideal_fg_forall_exists_comp_eq_specMap_iff_map_eq_bot j
  refine ⟨J, hJfg, fun T _ φ => ?_⟩
  rw [← hJ T φ, ← hZ (Spec.map (CommRingCat.ofHom φ))]

  have hs : Spec.map (CommRingCat.ofHom φ) ≫ 𝟙 (Spec (CommRingCat.of S)) = Spec.map (CommRingCat.ofHom φ) :=
    Category.comp_id _
  have key : ∀ (w : X ⟶ Y) (hw : w ≫ g = f),
      (pt T (Spec.map (CommRingCat.ofHom φ))
        (pullback.lift (pullback.fst f (Spec.map (CommRingCat.ofHom φ)))
            (pullback.snd f (Spec.map (CommRingCat.ofHom φ)) ≫ Spec.map (CommRingCat.ofHom φ))
            (by rw [Category.assoc, hs]; exact pullback.condition) ≫
          (pullback.fst f (𝟙 _) ≫ w))
        (by rw [Category.assoc, hφ w hw, ← Category.assoc, pullback.lift_snd, Category.assoc, hs])).1 =
      Spec.map (CommRingCat.ofHom φ) ≫ (pt S (𝟙 _) (pullback.fst f (𝟙 _) ≫ w) (hφ w hw)).1 :=
    fun w hw => hnat S T φ (𝟙 _) (Spec.map (CommRingCat.ofHom φ)) hs (pullback.fst f (𝟙 _) ≫ w) (hφ w hw)
  have hlift : ∀ w : X ⟶ Y,
      pullback.lift (pullback.fst f (Spec.map (CommRingCat.ofHom φ)))
          (pullback.snd f (Spec.map (CommRingCat.ofHom φ)) ≫ Spec.map (CommRingCat.ofHom φ))
          (by rw [Category.assoc, hs]; exact pullback.condition) ≫
        (pullback.fst f (𝟙 _) ≫ w) = pullback.fst f (Spec.map (CommRingCat.ofHom φ)) ≫ w := by
    intro w; rw [← Category.assoc, pullback.lift_fst]

  have pt_congr : ∀ (s : Spec (CommRingCat.of T) ⟶ Spec (CommRingCat.of S)) (a b : pullback f s ⟶ Y)
      (ha : a ≫ g = pullback.snd f s ≫ s) (hb : b ≫ g = pullback.snd f s ≫ s), a = b → pt T s a ha = pt T s b hb := by
    intro s a b ha hb hab; cases hab; rfl
  constructor
  · intro heq
    simp only [hpu, hpv]
    rw [← key u hu, ← key v hv]
    congr 1
    exact pt_congr _ _ _ _ _ (by rw [hlift u, hlift v, heq])
  · intro hpts
    have h1 : pt T (Spec.map (CommRingCat.ofHom φ)) _ _ = pt T (Spec.map (CommRingCat.ofHom φ)) _ _ :=
      Subtype.ext ((key u hu).trans (hpts.trans (key v hv).symm))
    have h2 := hinj T (Spec.map (CommRingCat.ofHom φ)) _ _ _ _ h1
    rwa [hlift u, hlift v] at h2
end S_AlgebraicGeometry_exists_ideal_fg_forall_pullback_fst_comp_eq_iff_map_eq_bot_of_isProper_of_flat
end FermatProofs
section

open CategoryTheory CategoryTheory.Limits NeronModelInfra GoodReductionJacobian open AlgebraicGeometry hiding exists_isClosedImmersion_locallyOfFinitePresentation_iff_comp_eq_of_isSeparated exists_scheme_represents_schemeHomOver_of_isProper_of_flat

theorem AlgebraicGeometry.exists_ideal_fg_forall_pullback_fst_comp_eq_iff_map_eq_bot_of_isProper_of_flat
    (S : Type) [CommRing S] {X Y : Scheme.{0}}
    (f : X ⟶ Spec (CommRingCat.of S)) (g : Y ⟶ Spec (CommRingCat.of S))
    [IsProper f] [Flat f] [LocallyOfFinitePresentation f]
    [IsSeparated g] [Flat g] [LocallyOfFinitePresentation g]
    (𝓛X : X.Modules) (hX₁ : Scheme.Modules.IsInvertible 𝓛X) (hX₂ : Scheme.Modules.ClosedImmersionBySections 𝓛X f)
    (𝓛Y : Y.Modules) (hY₁ : Scheme.Modules.IsInvertible 𝓛Y) (hY₂ : Scheme.Modules.ClosedImmersionBySections 𝓛Y g)
    (u v : X ⟶ Y) (hu : u ≫ g = f) (hv : v ≫ g = f) :
    ∃ J : Ideal S, J.FG ∧ ∀ (T : Type) [CommRing T] (φ : S →+* T),
      pullback.fst f (Spec.map (CommRingCat.ofHom φ)) ≫ u = pullback.fst f (Spec.map (CommRingCat.ofHom φ)) ≫ v ↔
        J.map φ = ⊥ := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_exists_ideal_fg_forall_pullback_fst_comp_eq_iff_map_eq_bot_of_isProper_of_flat.solution
end

namespace FermatProofs.S_AlgebraicGeometry_ProjSpace_flat_pi


attribute [local instance] MvPolynomial.gradedAlgebra

open CategoryTheory AlgebraicGeometry

universe u

theorem solution (R : Type u) [CommRing R] (n : ℕ) : Flat (ProjSpace.π R n) := by
  let 𝒜 := MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R

  have hflat : ∀ d : ℕ, Module.Flat R (𝒜 d) := by
    intro d
    refine Module.Flat.of_retract (Submodule.subtype (𝒜 d))
      ((DirectSum.component R ℕ (fun i => 𝒜 i) d).comp (DirectSum.decomposeLinearEquiv 𝒜).toLinearMap) ?_
    refine LinearMap.ext fun x => ?_
    obtain ⟨x, hx⟩ := x
    show (DirectSum.component R ℕ (fun i => 𝒜 i) d) (DirectSum.decompose 𝒜 x) = ⟨x, hx⟩
    rw [← DirectSum.apply_eq_component]
    exact Subtype.ext (DirectSum.decompose_of_mem_same 𝒜 hx)

  apply HasRingHomProperty.of_source_openCover (P := @Flat) (ProjSpace.affineOpenCover R n).openCover
  intro i
  change Fin (n + 1) at i
  have hi : (ProjSpace.affineOpenCover R n).openCover.f i ≫ ProjSpace.π R n =
      Spec.map (CommRingCat.ofHom (algebraMap R (HomogeneousLocalization.Away (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R) (MvPolynomial.X i)))) := ProjSpace.awayι_comp_π R n i
  rw [hi]
  apply HasRingHomProperty.appTop (P := @Flat)
  refine (HasRingHomProperty.Spec_iff (P := @Flat) (R := CommRingCat.of R) (S := CommRingCat.of (HomogeneousLocalization.Away (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R) (MvPolynomial.X i)))).mpr ?_
  show (algebraMap R (HomogeneousLocalization.Away (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R) (MvPolynomial.X i))).Flat

  have heq : (algebraMap R (HomogeneousLocalization.Away (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R) (MvPolynomial.X i))) =
      (HomogeneousLocalization.fromZeroRingHom 𝒜 (Submonoid.powers (MvPolynomial.X i))).comp
        ((GradedRing.projZeroRingHom' 𝒜).comp (algebraMap R (MvPolynomial (Fin (n + 1)) R))) := by
    refine RingHom.ext fun r => ?_
    show (HomogeneousLocalization.fromZeroRingHom 𝒜 _) (ProjSpace.grad0Equiv R n r) =
      (HomogeneousLocalization.fromZeroRingHom 𝒜 _) (GradedRing.projZeroRingHom' 𝒜 (algebraMap R _ r))
    congr 1
    apply Subtype.ext
    have hC : (MvPolynomial.C r : MvPolynomial (Fin (n + 1)) R) ∈ 𝒜 0 := (ProjSpace.grad0Equiv R n r).2
    show MvPolynomial.C r = ((GradedRing.projZeroRingHom' 𝒜) (MvPolynomial.C r) : MvPolynomial (Fin (n + 1)) R)
    first
      | (show MvPolynomial.C r = ((DirectSum.decompose 𝒜 (MvPolynomial.C r)) 0 : MvPolynomial (Fin (n + 1)) R)
         rw [DirectSum.decompose_of_mem_same 𝒜 hC])
      | (simp only [GradedRing.projZeroRingHom', RingHom.codRestrict_apply, GradedRing.projZeroRingHom_apply,
           GradedRing.proj_apply, DirectSum.decompose_of_mem_same 𝒜 hC])
      | (simp [GradedRing.projZeroRingHom', GradedRing.projZeroRingHom, DirectSum.decompose_of_mem_same 𝒜 hC])
  rw [heq]
  exact HomogeneousLocalization.Away.flat_fromZeroRingHom_comp_algebraMap_of_forall_flat 𝒜 hflat (MvPolynomial.X i)
    (ProjSpace.X_mem_one R n i)
end S_AlgebraicGeometry_ProjSpace_flat_pi
end FermatProofs
section


attribute [local instance] MvPolynomial.gradedAlgebra

open CategoryTheory AlgebraicGeometry

universe u

theorem AlgebraicGeometry.ProjSpace.flat_pi (R : Type u) [CommRing R] (n : ℕ) : Flat (ProjSpace.π R n) := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_ProjSpace_flat_pi.solution
end
namespace FermatProofs.S_AlgebraicGeometry_ProjSpace_locallyOfFinitePresentation_pi


attribute [local instance] MvPolynomial.gradedAlgebra

open CategoryTheory AlgebraicGeometry

universe u

namespace ProjPiLfpAux

open MvPolynomial HomogeneousLocalization

variable (R : Type u) [CommRing R] (n : ℕ)

local notation "𝒜" => MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R

theorem finitePresentation_away (i : Fin (n + 1)) :
    Algebra.FinitePresentation R (Away 𝒜 (MvPolynomial.X i)) := by
  classical
  let ι := {k : Fin (n + 1) // k ≠ i}
  let α : MvPolynomial ι R →ₐ[R] Away 𝒜 (MvPolynomial.X i) := MvPolynomial.aeval fun k => ProjSpace.ratio R n i k.1
  have hsurj : Function.Surjective α := by
    rw [← AlgHom.range_eq_top, MvPolynomial.aeval_range, eq_top_iff, ← ProjSpace.adjoin_range_ratio R n i,
      Algebra.adjoin_le_iff]
    rintro _ ⟨k, rfl⟩
    by_cases hk : k = i
    · subst hk; rw [ProjSpace.ratio_self]; exact Subalgebra.one_mem _
    · exact Algebra.subset_adjoin ⟨⟨k, hk⟩, rfl⟩
  let β₀ : MvPolynomial (Fin (n + 1)) R →ₐ[R] MvPolynomial ι R :=
    MvPolynomial.aeval fun k => if hk : k = i then 1 else MvPolynomial.X ⟨k, hk⟩
  have hβ₀i : β₀ (MvPolynomial.X i) = 1 := by simp [β₀]
  have hβ₀k : ∀ k : ι, β₀ (MvPolynomial.X k.1) = MvPolynomial.X k := fun k => by simp [β₀, k.2]
  have hunit : IsUnit ((β₀ : MvPolynomial (Fin (n + 1)) R →+* MvPolynomial ι R) (MvPolynomial.X i)) := by
    rw [AlgHom.coe_toRingHom, hβ₀i]; exact isUnit_one
  let β₁ : Localization.Away (MvPolynomial.X i : MvPolynomial (Fin (n + 1)) R) →+* MvPolynomial ι R :=
    IsLocalization.Away.lift (S := Localization.Away (MvPolynomial.X i : MvPolynomial (Fin (n + 1)) R))
      (MvPolynomial.X i : MvPolynomial (Fin (n + 1)) R) hunit
  have hβ₁ : ∀ q, β₁ (algebraMap (MvPolynomial (Fin (n + 1)) R) (Localization.Away (MvPolynomial.X i : MvPolynomial (Fin (n + 1)) R)) q) = β₀ q := fun q =>
    IsLocalization.Away.lift_eq (S := Localization.Away (MvPolynomial.X i : MvPolynomial (Fin (n + 1)) R)) _ hunit q

  have hβα_X : ∀ k : ι, β₁ ((α (MvPolynomial.X k)).val) = MvPolynomial.X k := by
    intro k
    have hαk : α (MvPolynomial.X k) = ProjSpace.ratio R n i k.1 := MvPolynomial.aeval_X _ k
    rw [hαk]
    have hmul : (ProjSpace.ratio R n i k.1).val * algebraMap (MvPolynomial (Fin (n + 1)) R) (Localization.Away (MvPolynomial.X i : MvPolynomial (Fin (n + 1)) R)) (MvPolynomial.X i) =
        algebraMap (MvPolynomial (Fin (n + 1)) R) (Localization.Away (MvPolynomial.X i : MvPolynomial (Fin (n + 1)) R)) (MvPolynomial.X k.1) := by
      rw [ProjSpace.ratio, Away.val_mk, Localization.mk_eq_mk']
      convert IsLocalization.mk'_spec (Localization.Away (MvPolynomial.X i : MvPolynomial (Fin (n + 1)) R)) (MvPolynomial.X k.1)
        (⟨MvPolynomial.X i ^ 1, 1, rfl⟩ : Submonoid.powers (MvPolynomial.X i : MvPolynomial (Fin (n + 1)) R)) using 2
      simp
    have := congrArg β₁ hmul
    rw [map_mul, hβ₁, hβ₁] at this
    change _ * β₀ (MvPolynomial.X i) = β₀ (MvPolynomial.X k.1) at this
    rwa [hβ₀i, mul_one, hβ₀k] at this
  have hβα_C : ∀ r : R, β₁ ((α (MvPolynomial.C r)).val) = MvPolynomial.C r := by
    intro r
    rw [MvPolynomial.algHom_C, ProjSpace.val_algebraMap, hβ₁]
    exact MvPolynomial.algHom_C β₀ r
  let β : Away 𝒜 (MvPolynomial.X i) →+* MvPolynomial ι R :=
    β₁.comp (algebraMap (Away 𝒜 (MvPolynomial.X i)) (Localization.Away (MvPolynomial.X i)))
  have hβ : ∀ z, β z = β₁ z.val := fun z => rfl
  have hβα : β.comp α.toRingHom = RingHom.id _ := by
    apply MvPolynomial.ringHom_ext
    · intro r; rw [RingHom.comp_apply, hβ]; exact hβα_C r
    · intro k; rw [RingHom.comp_apply, hβ]; exact hβα_X k
  have hinj : Function.Injective α := by
    intro a b hab
    have ha := RingHom.congr_fun hβα a
    have hb := RingHom.congr_fun hβα b
    simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, RingHom.id_apply] at ha hb
    rw [← ha, ← hb, hab]
  have : Finite ι := inferInstance
  exact Algebra.FinitePresentation.equiv (AlgEquiv.ofBijective α ⟨hinj, hsurj⟩)

end ProjPiLfpAux

theorem solution (R : Type u) [CommRing R] (n : ℕ) :
    LocallyOfFinitePresentation (ProjSpace.π R n) := by
  rw [IsZariskiLocalAtSource.iff_of_openCover (P := @LocallyOfFinitePresentation) (ProjSpace.affineOpenCover R n).openCover]
  intro j
  have h := ProjSpace.awayι_comp_π R n j
  rw [ProjSpace.affineOpenCover_f]
  erw [h]
  show @LocallyOfFinitePresentation (Spec _) (Spec _) (Spec.map (CommRingCat.ofHom (algebraMap R
    (HomogeneousLocalization.Away (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R)
      (MvPolynomial.X (j : Fin (n + 1)) : MvPolynomial (Fin (n + 1)) R)))))
  rw [HasRingHomProperty.Spec_iff (P := @LocallyOfFinitePresentation), CommRingCat.hom_ofHom, RingHom.finitePresentation_algebraMap]
  exact ProjPiLfpAux.finitePresentation_away R n j
end S_AlgebraicGeometry_ProjSpace_locallyOfFinitePresentation_pi
end FermatProofs
section


attribute [local instance] MvPolynomial.gradedAlgebra

open CategoryTheory AlgebraicGeometry

universe u

theorem AlgebraicGeometry.ProjSpace.locallyOfFinitePresentation_pi (R : Type u) [CommRing R] (n : ℕ) :
    LocallyOfFinitePresentation (ProjSpace.π R n) := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_ProjSpace_locallyOfFinitePresentation_pi.solution
end
namespace FermatProofs.S_AlgebraicGeometry_Polarisation_exists_isIso_comp_fst_comp_fst_eq_and_translate_comp_eq_of_isPullback


open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian AlgebraicGeometry.Polarisation

namespace TranslationBaseChange

theorem mul_val_congr {S : Type} [CommRing S] {A : Scheme.{0}} {f : A ⟶ Spec (CommRingCat.of S)} (L : RelativeGroupLaw S f)
    {T : Scheme.{0}} {t₁ t₂ : T ⟶ Spec (CommRingCat.of S)} (h : t₁ = t₂)
    (P₁ Q₁ : SchemeHomOver t₁ f) (P₂ Q₂ : SchemeHomOver t₂ f) (hP : P₁.1 = P₂.1) (hQ : Q₁.1 = Q₂.1) :
    (L.mul t₁ P₁ Q₁).1 = (L.mul t₂ P₂ Q₂).1 := by
  subst h
  obtain rfl : P₁ = P₂ := Subtype.ext hP
  obtain rfl : Q₁ = Q₂ := Subtype.ext hQ
  rfl

theorem translate_fst' {S : Type} [CommRing S] {A : Scheme.{0}} (f : A ⟶ Spec (CommRingCat.of S)) (L : RelativeGroupLaw S f)
    {R : Type} [CommRing R] (t : Spec (CommRingCat.of R) ⟶ Spec (CommRingCat.of S)) (x : SchemeHomOver t f) :
    Polarisation.translate f L t x ≫ pullback.fst f t =
      (L.mul (pullback.snd f t ≫ t) ⟨pullback.fst f t, pullback.condition⟩ (GoodReductionJacobian.schemeHomOverComp (pullback.snd f t) rfl x)).1 :=
  pullback.lift_fst _ _ _

end TranslationBaseChange

theorem solution
    {S T : Type} [CommRing S] [CommRing T] (φ : S →+* T)
    {A A' : Scheme.{0}} {f : A ⟶ Spec (CommRingCat.of S)} {f' : A' ⟶ Spec (CommRingCat.of T)}
    (L : RelativeGroupLaw S f) (L' : RelativeGroupLaw T f')
    (gA : A' ⟶ A) (hg : CategoryTheory.IsPullback gA f' f (Spec.map (CommRingCat.ofHom φ)))
    (hmul : ∀ {T'' : Scheme.{0}} (t'' : T'' ⟶ Spec (CommRingCat.of T)) (x y : SchemeHomOver t'' f'),
      (L'.mul t'' x y).1 ≫ gA =
        (L.mul (t'' ≫ Spec.map (CommRingCat.ofHom φ))
          ⟨x.1 ≫ gA, by rw [Category.assoc, hg.w, ← Category.assoc, x.2]⟩
          ⟨y.1 ≫ gA, by rw [Category.assoc, hg.w, ← Category.assoc, y.2]⟩).1)
    (x₀ : SchemeHomOver (𝟙 (Spec (CommRingCat.of S))) f) (x : SchemeHomOver (𝟙 (Spec (CommRingCat.of T))) f')
    (hx : x.1 ≫ gA = Spec.map (CommRingCat.ofHom φ) ≫ x₀.1) :
    ∃ κ : pullback f' (𝟙 (Spec (CommRingCat.of T))) ⟶
        pullback (pullback.snd f (𝟙 (Spec (CommRingCat.of S)))) (Spec.map (CommRingCat.ofHom φ)),
      IsIso κ ∧
      κ ≫ pullback.fst (pullback.snd f (𝟙 (Spec (CommRingCat.of S)))) (Spec.map (CommRingCat.ofHom φ)) ≫
          pullback.fst f (𝟙 (Spec (CommRingCat.of S))) =
        pullback.fst f' (𝟙 (Spec (CommRingCat.of T))) ≫ gA ∧
      Polarisation.translate f' L' (𝟙 (Spec (CommRingCat.of T))) x ≫ κ ≫
          pullback.fst (pullback.snd f (𝟙 (Spec (CommRingCat.of S)))) (Spec.map (CommRingCat.ofHom φ)) =
        κ ≫ pullback.fst (pullback.snd f (𝟙 (Spec (CommRingCat.of S)))) (Spec.map (CommRingCat.ofHom φ)) ≫
          Polarisation.translate f L (𝟙 (Spec (CommRingCat.of S))) x₀ := by

  have hsq : (pullback.fst f' (𝟙 (Spec (CommRingCat.of T))) ≫ gA) ≫ f =
      (pullback.snd f' (𝟙 (Spec (CommRingCat.of T))) ≫ Spec.map (CommRingCat.ofHom φ)) ≫ 𝟙 _ := by
    rw [Category.comp_id, Category.assoc, hg.w, ← Category.assoc, pullback.condition, Category.assoc, Category.id_comp]

  let a : pullback f' (𝟙 (Spec (CommRingCat.of T))) ⟶ pullback f (𝟙 (Spec (CommRingCat.of S))) :=
    pullback.lift (pullback.fst f' (𝟙 _) ≫ gA) (pullback.snd f' (𝟙 _) ≫ Spec.map (CommRingCat.ofHom φ)) hsq
  have ha₁ : a ≫ pullback.fst f (𝟙 _) = pullback.fst f' (𝟙 _) ≫ gA := pullback.lift_fst _ _ _
  have ha₂ : a ≫ pullback.snd f (𝟙 _) = pullback.snd f' (𝟙 _) ≫ Spec.map (CommRingCat.ofHom φ) := pullback.lift_snd _ _ _

  let κ : pullback f' (𝟙 (Spec (CommRingCat.of T))) ⟶
      pullback (pullback.snd f (𝟙 (Spec (CommRingCat.of S)))) (Spec.map (CommRingCat.ofHom φ)) :=
    pullback.lift a (pullback.snd f' (𝟙 _)) ha₂
  have hκ₁ : κ ≫ pullback.fst _ _ = a := pullback.lift_fst _ _ _
  have hκ₂ : κ ≫ pullback.snd _ _ = pullback.snd f' (𝟙 _) := pullback.lift_snd _ _ _

  have hsq' : (pullback.fst (pullback.snd f (𝟙 (Spec (CommRingCat.of S)))) (Spec.map (CommRingCat.ofHom φ)) ≫
        pullback.fst f (𝟙 _)) ≫ f =
      pullback.snd (pullback.snd f (𝟙 (Spec (CommRingCat.of S)))) (Spec.map (CommRingCat.ofHom φ)) ≫
        Spec.map (CommRingCat.ofHom φ) := by
    rw [Category.assoc, pullback.condition, Category.comp_id, pullback.condition]
  let a' : pullback (pullback.snd f (𝟙 (Spec (CommRingCat.of S)))) (Spec.map (CommRingCat.ofHom φ)) ⟶ A' :=
    hg.lift (pullback.fst _ _ ≫ pullback.fst f (𝟙 _)) (pullback.snd _ _) hsq'
  have ha'₁ : a' ≫ gA = pullback.fst _ _ ≫ pullback.fst f (𝟙 _) := hg.lift_fst _ _ _
  have ha'₂ : a' ≫ f' = pullback.snd _ _ := hg.lift_snd _ _ _
  let κ' : pullback (pullback.snd f (𝟙 (Spec (CommRingCat.of S)))) (Spec.map (CommRingCat.ofHom φ)) ⟶
      pullback f' (𝟙 (Spec (CommRingCat.of T))) :=
    pullback.lift a' (pullback.snd _ _) (by rw [ha'₂, Category.comp_id])
  have hκ'₁ : κ' ≫ pullback.fst f' (𝟙 _) = a' := pullback.lift_fst _ _ _
  have hκ'₂ : κ' ≫ pullback.snd f' (𝟙 _) = pullback.snd _ _ := pullback.lift_snd _ _ _

  have h1 : κ ≫ κ' = 𝟙 _ := by
    apply pullback.hom_ext
    · rw [Category.assoc, hκ'₁, Category.id_comp]
      apply hg.hom_ext
      · rw [Category.assoc, ha'₁, ← Category.assoc, hκ₁, ha₁]
      · rw [Category.assoc, ha'₂, hκ₂, pullback.condition, Category.comp_id]
    · rw [Category.assoc, hκ'₂, hκ₂, Category.id_comp]
  have h2 : κ' ≫ κ = 𝟙 _ := by
    apply pullback.hom_ext
    · rw [Category.assoc, hκ₁, Category.id_comp]
      apply pullback.hom_ext
      · rw [Category.assoc, ha₁, ← Category.assoc, hκ'₁, ha'₁]
      · rw [Category.assoc, ha₂, ← Category.assoc, hκ'₂, pullback.condition]
    · rw [Category.assoc, hκ₂, hκ'₂, Category.id_comp]
  refine ⟨κ, ⟨⟨κ', h1, h2⟩⟩, ?_, ?_⟩
  · rw [← Category.assoc, hκ₁, ha₁]
  ·
    rw [← Category.assoc κ, hκ₁]
    apply pullback.hom_ext
    · rw [Category.assoc, ha₁, ← Category.assoc, TranslationBaseChange.translate_fst', Category.assoc, TranslationBaseChange.translate_fst']

      rw [hmul]
      have hnat := congrArg Subtype.val
        (L.mul_natural (pullback.snd f (𝟙 (Spec (CommRingCat.of S))) ≫ 𝟙 _)
          (a ≫ pullback.snd f (𝟙 (Spec (CommRingCat.of S))) ≫ 𝟙 _) a rfl
          ⟨pullback.fst f (𝟙 _), pullback.condition⟩
          (GoodReductionJacobian.schemeHomOverComp (pullback.snd f (𝟙 (Spec (CommRingCat.of S)))) rfl x₀))
      rw [GoodReductionJacobian.schemeHomOverComp_coe] at hnat
      rw [hnat]
      apply TranslationBaseChange.mul_val_congr L
      · rw [← Category.assoc, ha₂, Category.comp_id, Category.assoc, Category.comp_id]
      · rw [GoodReductionJacobian.schemeHomOverComp_coe, ha₁]
      · show (pullback.snd f' (𝟙 _) ≫ x.1) ≫ gA = a ≫ pullback.snd f (𝟙 _) ≫ x₀.1
        rw [Category.assoc, hx, ← Category.assoc, ← ha₂, Category.assoc]
    · rw [Category.assoc, ha₂, ← Category.assoc, Polarisation.translate_snd, Category.assoc, Polarisation.translate_snd, ha₂]
end S_AlgebraicGeometry_Polarisation_exists_isIso_comp_fst_comp_fst_eq_and_translate_comp_eq_of_isPullback
end FermatProofs
section


open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian AlgebraicGeometry.Polarisation

theorem AlgebraicGeometry.Polarisation.exists_isIso_comp_fst_comp_fst_eq_and_translate_comp_eq_of_isPullback
    {S T : Type} [CommRing S] [CommRing T] (φ : S →+* T)
    {A A' : Scheme.{0}} {f : A ⟶ Spec (CommRingCat.of S)} {f' : A' ⟶ Spec (CommRingCat.of T)}
    (L : RelativeGroupLaw S f) (L' : RelativeGroupLaw T f')
    (gA : A' ⟶ A) (hg : CategoryTheory.IsPullback gA f' f (Spec.map (CommRingCat.ofHom φ)))
    (hmul : ∀ {T'' : Scheme.{0}} (t'' : T'' ⟶ Spec (CommRingCat.of T)) (x y : SchemeHomOver t'' f'),
      (L'.mul t'' x y).1 ≫ gA =
        (L.mul (t'' ≫ Spec.map (CommRingCat.ofHom φ))
          ⟨x.1 ≫ gA, by rw [Category.assoc, hg.w, ← Category.assoc, x.2]⟩
          ⟨y.1 ≫ gA, by rw [Category.assoc, hg.w, ← Category.assoc, y.2]⟩).1)
    (x₀ : SchemeHomOver (𝟙 (Spec (CommRingCat.of S))) f) (x : SchemeHomOver (𝟙 (Spec (CommRingCat.of T))) f')
    (hx : x.1 ≫ gA = Spec.map (CommRingCat.ofHom φ) ≫ x₀.1) :
    ∃ κ : pullback f' (𝟙 (Spec (CommRingCat.of T))) ⟶
        pullback (pullback.snd f (𝟙 (Spec (CommRingCat.of S)))) (Spec.map (CommRingCat.ofHom φ)),
      IsIso κ ∧
      κ ≫ pullback.fst (pullback.snd f (𝟙 (Spec (CommRingCat.of S)))) (Spec.map (CommRingCat.ofHom φ)) ≫
          pullback.fst f (𝟙 (Spec (CommRingCat.of S))) =
        pullback.fst f' (𝟙 (Spec (CommRingCat.of T))) ≫ gA ∧
      Polarisation.translate f' L' (𝟙 (Spec (CommRingCat.of T))) x ≫ κ ≫
          pullback.fst (pullback.snd f (𝟙 (Spec (CommRingCat.of S)))) (Spec.map (CommRingCat.ofHom φ)) =
        κ ≫ pullback.fst (pullback.snd f (𝟙 (Spec (CommRingCat.of S)))) (Spec.map (CommRingCat.ofHom φ)) ≫
          Polarisation.translate f L (𝟙 (Spec (CommRingCat.of S))) x₀ := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_Polarisation_exists_isIso_comp_fst_comp_fst_eq_and_translate_comp_eq_of_isPullback.solution
end
namespace FermatProofs.S_AlgebraicGeometry_FramedPolarisedAbelianScheme_exists_ideal_fg_forall_isPullback_translate_comp_eq_iff_map_eq_bot_of_section


attribute [local instance] MvPolynomial.gradedAlgebra

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian AlgebraicGeometry.Polarisation
open scoped BigOperators TensorProduct

theorem solution
    {g N n : ℕ} {S : Type} [CommRing S] (X : FramedPolarisedAbelianScheme g N n S)
    (U : Matrix (Fin (N + 1)) (Fin (N + 1)) S) (hU : IsUnit U) (x₀ : SchemeHomOver (𝟙 (Spec (CommRingCat.of S))) X.f) :
    ∃ J : Ideal S, J.FG ∧ ∀ (T : Type) [CommRing T] (φ : S →+* T) (Y : FramedPolarisedAbelianScheme g N n T),
      FramedPolarisedAbelianScheme.IsPullback φ X Y →
      ∀ (P' : Scheme.Modules.ProjPresentation Y.pol Y.f N),
        (∀ i : Fin (N + 1), P'.σ i =
          ∑ j : Fin (N + 1), ((Y.f.appLE ⊤ ⊤ le_top).hom ((Scheme.ΓSpecIso (CommRingCat.of T)).inv.hom (φ (U i j)))) • Y.frame.σ j) →
        ∀ x : SchemeHomOver (𝟙 (Spec (CommRingCat.of T))) Y.f,
          (letI : Algebra S T := φ.toAlgebra;
            x.1 ≫ Y.frame.toProj ≫ ProjSpace.map S T N = Spec.map (CommRingCat.ofHom φ) ≫ x₀.1 ≫ X.frame.toProj) →
          (Polarisation.translate Y.f Y.L (𝟙 (Spec (CommRingCat.of T))) x ≫ pullback.fst Y.f (𝟙 (Spec (CommRingCat.of T))) ≫ Y.frame.toProj =
              pullback.fst Y.f (𝟙 (Spec (CommRingCat.of T))) ≫ P'.toProj ↔
            J.map φ = ⊥) := by
  classical
  have hsm : Smooth X.f := X.bundle.smooth
  have hpr : IsProper X.f := X.bundle.proper

  obtain ⟨XU, PX, hc1, hb1, hXUeq, hPXσ⟩ := AlgebraicGeometry.FramedPolarisedAbelianScheme.exists_isChangeOfFrame X U hU
  have hPXproj : PX.toProj = X.frame.toProj ≫ ProjSpace.linMap S N U hU :=
    Scheme.Modules.ProjPresentation.toProj_eq_comp_linMap_of_sigma_eq_sum_smul X.frame PX U hU hPXσ

  obtain ⟨LP, 𝔓P, h𝔓P, hloc⟩ := AlgebraicGeometry.ProjSpace.exists_projPresentation_toProj_eq_and_locallyTrivial
    (𝟙 (Proj (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) S)))
  have hP₁ : Scheme.Modules.IsInvertible LP := ⟨hloc⟩
  have hP₂ : Scheme.Modules.ClosedImmersionBySections LP
      (𝟙 (Proj (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) S)) ≫ ProjSpace.π S N) :=
    ⟨N, 𝔓P, by rw [h𝔓P]; infer_instance⟩
  have : IsSeparated (𝟙 (Proj (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) S)) ≫ ProjSpace.π S N) := by
    rw [Category.id_comp]; infer_instance
  have : Flat (𝟙 (Proj (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) S)) ≫ ProjSpace.π S N) := by
    rw [Category.id_comp]; exact AlgebraicGeometry.ProjSpace.flat_pi S N
  have : LocallyOfFinitePresentation (𝟙 (Proj (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) S)) ≫ ProjSpace.π S N) := by
    rw [Category.id_comp]; exact AlgebraicGeometry.ProjSpace.locallyOfFinitePresentation_pi S N

  have : IsIso (pullback.fst X.f (𝟙 (Spec (CommRingCat.of S)))) := inferInstance
  let u : X.A ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) S) :=
    inv (pullback.fst X.f (𝟙 (Spec (CommRingCat.of S)))) ≫ Polarisation.translate X.f X.L (𝟙 _) x₀ ≫
      pullback.fst X.f (𝟙 (Spec (CommRingCat.of S))) ≫ X.frame.toProj
  have hpr1 : pullback.fst X.f (𝟙 (Spec (CommRingCat.of S))) ≫ X.f = pullback.snd X.f (𝟙 _) := by
    rw [pullback.condition, Category.comp_id]
  have hu : u ≫ (𝟙 _ ≫ ProjSpace.π S N) = X.f := by
    simp only [u, Category.id_comp, Category.assoc, X.frame.toProj_π]
    rw [hpr1, Polarisation.translate_snd, ← hpr1, IsIso.inv_hom_id_assoc]
  have hv : PX.toProj ≫ (𝟙 _ ≫ ProjSpace.π S N) = X.f := by rw [Category.id_comp, PX.toProj_π]
  obtain ⟨J, hJfg, hJ⟩ :=
    AlgebraicGeometry.exists_ideal_fg_forall_pullback_fst_comp_eq_iff_map_eq_bot_of_isProper_of_flat S X.f
      (𝟙 _ ≫ ProjSpace.π S N) X.pol X.pol_isInvertible X.pol_veryAmple LP hP₁ hP₂ u PX.toProj hu hv
  refine ⟨J, hJfg, fun T _ φ Y hY P' hP'σ x hpin => ?_⟩
  rw [← hJ T φ]
  obtain ⟨gA, hg, hmul, hP, ⟨ιpol⟩, hproj⟩ := id hY
  let : Algebra S T := φ.toAlgebra

  have hUφ : IsUnit (U.map (algebraMap S T)) := hU.map (algebraMap S T).mapMatrix
  have hP'proj : P'.toProj = Y.frame.toProj ≫ ProjSpace.linMap T N (U.map (algebraMap S T)) hUφ :=
    Scheme.Modules.ProjPresentation.toProj_eq_comp_linMap_of_sigma_eq_sum_smul Y.frame P' (U.map (algebraMap S T)) hUφ
      (fun i => by rw [hP'σ i]; rfl)
  have hBC : P'.toProj ≫ ProjSpace.map S T N = gA ≫ PX.toProj := by
    rw [hP'proj, hPXproj, Category.assoc, AlgebraicGeometry.ProjSpace.linMap_map_comp_map (R := S) (A := T) N U hU hUφ,
      ← Category.assoc, hproj, Category.assoc]

  have := X.frame_isClosedImmersion
  have hx : x.1 ≫ gA = Spec.map (CommRingCat.ofHom φ) ≫ x₀.1 := by
    rw [← cancel_mono X.frame.toProj, Category.assoc, Category.assoc, ← hproj]
    simpa only [Category.assoc] using hpin
  obtain ⟨κ, -, hκ1, hκ2⟩ := AlgebraicGeometry.Polarisation.exists_isIso_comp_fst_comp_fst_eq_and_translate_comp_eq_of_isPullback φ X.L Y.L gA hg hmul x₀ x hx

  set μ := κ ≫ pullback.fst (pullback.snd X.f (𝟙 (Spec (CommRingCat.of S)))) (Spec.map (CommRingCat.ofHom φ)) with hμ
  have hμ1 : μ ≫ pullback.fst X.f (𝟙 _) = pullback.fst Y.f (𝟙 _) ≫ gA := by rw [hμ, Category.assoc, hκ1]
  have hμ2 : Polarisation.translate Y.f Y.L (𝟙 _) x ≫ μ = μ ≫ Polarisation.translate X.f X.L (𝟙 _) x₀ := by
    rw [hμ]; simpa only [Category.assoc] using hκ2

  let κ' : pullback Y.f (𝟙 (Spec (CommRingCat.of T))) ⟶ pullback X.f (Spec.map (CommRingCat.ofHom φ)) :=
    pullback.fst Y.f (𝟙 _) ≫ hg.isoPullback.hom
  have hκ' : κ' ≫ pullback.fst X.f (Spec.map (CommRingCat.ofHom φ)) = pullback.fst Y.f (𝟙 _) ≫ gA := by
    simp only [κ', Category.assoc, IsPullback.isoPullback_hom_fst]
  have : IsIso (pullback.fst Y.f (𝟙 (Spec (CommRingCat.of T)))) := inferInstance
  have : Epi κ' := by simp only [κ']; infer_instance

  have e1 : κ' ≫ pullback.fst X.f (Spec.map (CommRingCat.ofHom φ)) ≫ u =
      Polarisation.translate Y.f Y.L (𝟙 _) x ≫ pullback.fst Y.f (𝟙 _) ≫ Y.frame.toProj ≫ ProjSpace.map S T N := by
    calc κ' ≫ pullback.fst X.f (Spec.map (CommRingCat.ofHom φ)) ≫ u
        = (κ' ≫ pullback.fst X.f (Spec.map (CommRingCat.ofHom φ))) ≫
            inv (pullback.fst X.f (𝟙 (Spec (CommRingCat.of S)))) ≫ Polarisation.translate X.f X.L (𝟙 _) x₀ ≫
              pullback.fst X.f (𝟙 (Spec (CommRingCat.of S))) ≫ X.frame.toProj := by
          simp only [u, Category.assoc]
      _ = (μ ≫ pullback.fst X.f (𝟙 _)) ≫
            inv (pullback.fst X.f (𝟙 (Spec (CommRingCat.of S)))) ≫ Polarisation.translate X.f X.L (𝟙 _) x₀ ≫
              pullback.fst X.f (𝟙 (Spec (CommRingCat.of S))) ≫ X.frame.toProj := by rw [hκ', hμ1]
      _ = (Polarisation.translate Y.f Y.L (𝟙 _) x ≫ μ) ≫
              pullback.fst X.f (𝟙 (Spec (CommRingCat.of S))) ≫ X.frame.toProj := by
          rw [hμ2]; simp only [Category.assoc, IsIso.hom_inv_id_assoc]
      _ = Polarisation.translate Y.f Y.L (𝟙 _) x ≫ (μ ≫ pullback.fst X.f (𝟙 _)) ≫ X.frame.toProj := by
          simp only [Category.assoc]
      _ = Polarisation.translate Y.f Y.L (𝟙 _) x ≫ pullback.fst Y.f (𝟙 _) ≫ Y.frame.toProj ≫ ProjSpace.map S T N := by
          rw [hμ1, hproj]; simp only [Category.assoc]
  have e2 : κ' ≫ pullback.fst X.f (Spec.map (CommRingCat.ofHom φ)) ≫ PX.toProj =
      pullback.fst Y.f (𝟙 _) ≫ P'.toProj ≫ ProjSpace.map S T N := by
    rw [← Category.assoc, hκ', Category.assoc, ← hBC]
  constructor
  · intro H
    apply (cancel_epi κ').mp
    rw [e1, e2]
    simpa only [Category.assoc] using congrArg (· ≫ ProjSpace.map S T N) H
  · intro H'
    apply (AlgebraicGeometry.ProjSpace.isPullback_map S T N).hom_ext
    · have := congrArg (fun k => κ' ≫ k) H'
      simp only [e1, e2] at this
      simpa only [Category.assoc] using this
    · simp only [Category.assoc, Y.frame.toProj_π, P'.toProj_π]
      rw [pullback.condition, Category.comp_id, Polarisation.translate_snd]
end S_AlgebraicGeometry_FramedPolarisedAbelianScheme_exists_ideal_fg_forall_isPullback_translate_comp_eq_iff_map_eq_bot_of_section
end FermatProofs
section


attribute [local instance] MvPolynomial.gradedAlgebra

open CategoryTheory CategoryTheory.Limits NeronModelInfra GoodReductionJacobian AlgebraicGeometry.Polarisation open AlgebraicGeometry hiding exists_ideal_fg_forall_pullback_fst_comp_eq_iff_map_eq_bot_of_isProper_of_flat
open scoped BigOperators TensorProduct

theorem AlgebraicGeometry.FramedPolarisedAbelianScheme.exists_ideal_fg_forall_isPullback_translate_comp_eq_iff_map_eq_bot_of_section
    {g N n : ℕ} {S : Type} [CommRing S] (X : FramedPolarisedAbelianScheme g N n S)
    (U : Matrix (Fin (N + 1)) (Fin (N + 1)) S) (hU : IsUnit U) (x₀ : SchemeHomOver (𝟙 (Spec (CommRingCat.of S))) X.f) :
    ∃ J : Ideal S, J.FG ∧ ∀ (T : Type) [CommRing T] (φ : S →+* T) (Y : FramedPolarisedAbelianScheme g N n T),
      FramedPolarisedAbelianScheme.IsPullback φ X Y →
      ∀ (P' : Scheme.Modules.ProjPresentation Y.pol Y.f N),
        (∀ i : Fin (N + 1), P'.σ i =
          ∑ j : Fin (N + 1), ((Y.f.appLE ⊤ ⊤ le_top).hom ((Scheme.ΓSpecIso (CommRingCat.of T)).inv.hom (φ (U i j)))) • Y.frame.σ j) →
        ∀ x : SchemeHomOver (𝟙 (Spec (CommRingCat.of T))) Y.f,
          (letI : Algebra S T := φ.toAlgebra;
            x.1 ≫ Y.frame.toProj ≫ ProjSpace.map S T N = Spec.map (CommRingCat.ofHom φ) ≫ x₀.1 ≫ X.frame.toProj) →
          (Polarisation.translate Y.f Y.L (𝟙 (Spec (CommRingCat.of T))) x ≫ pullback.fst Y.f (𝟙 (Spec (CommRingCat.of T))) ≫ Y.frame.toProj =
              pullback.fst Y.f (𝟙 (Spec (CommRingCat.of T))) ≫ P'.toProj ↔
            J.map φ = ⊥) := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_FramedPolarisedAbelianScheme_exists_ideal_fg_forall_isPullback_translate_comp_eq_iff_map_eq_bot_of_section.solution
end
