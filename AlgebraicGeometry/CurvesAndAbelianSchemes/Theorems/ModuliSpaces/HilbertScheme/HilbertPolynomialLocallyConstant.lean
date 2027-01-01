import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.ModuliSpaces.HilbertScheme.GeometricFibreHilbertFunction
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.ProjPresentation.BaseChange
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.ModuliSpaces.HilbertFunctor.UniformCover
namespace FermatProofs.S_AlgebraicGeometry_exists_cover_forall_geomFibreH0Finrank_tensorPow_eq_eval_of_isClosedImmersion_of_flat_of_locallyOfFinitePresentation

p2m_open "MvPolynomial CategoryTheory CategoryTheory.Limits AlgebraicGeometry FermatProofs.S_AlgebraicGeometry_exists_cover_forall_geomFibreH0Finrank_tensorPow_eq_eval_of_isClosedImmersion_of_flat_of_locallyOfFinitePresentation.AlgebraicGeometry AlgebraicGeometry.HilbertFunctor FermatProofs.S_AlgebraicGeometry_exists_cover_forall_geomFibreH0Finrank_tensorPow_eq_eval_of_isClosedImmersion_of_flat_of_locallyOfFinitePresentation.AlgebraicGeometry.HilbertFunctor NeronModelInfra GoodReductionJacobian"
p2m_open "CategoryTheory.MonoidalCategory"
attribute [local instance] MvPolynomial.gradedAlgebra

namespace AlgebraicGeometry p2m_export "AlgebraicGeometry" "Scheme.Modules.pullback Spec Spec.map Scheme Flat IsClosedImmersion Scheme.Modules LocallyOfFinitePresentation Scheme.Modules.IsInvertible Scheme.Modules.ProjPresentation Scheme.Modules.ClosedImmersionBySections ProjSpace.π Scheme.Modules.geomFibreH0Finrank exists_forall_geomFibreH0Finrank_tensorPow_eq_hilbertFunctionOf_of_point_geomFibre_of_hom Scheme.Modules.ProjPresentation.exists_baseChange_of_isPullback HilbertFunctor.exists_uniform_cover_forall_geomFibre_ideal_eq_point_of_isClosedImmersion_of_flat_of_locallyOfFinitePresentation" namespace HilbertFunctor p2m_export "AlgebraicGeometry.HilbertFunctor" "piece hilbertFunctionOf" end HilbertFunctor end AlgebraicGeometry
p2m_open_scoped "AlgebraicGeometry AlgebraicGeometry.HilbertFunctor" in

theorem AlgebraicGeometry.HilbertFunctor.cast_hilbertFunctionOf_eq_eval (n : ℕ) (P : Polynomial ℚ) (m : ℕ)
    (hw : ∃ (K : Type) (_ : Field K) (I : Ideal (MvPolynomial (Fin (n + 1)) K)),
      (∀ p ∈ I, ∀ d : ℕ, homogeneousComponent d p ∈ I) ∧
      ∃ d₁ : ℕ, ∀ d : ℕ, d₁ ≤ d → (Module.finrank K (piece I d) : ℚ) = P.eval (d : ℚ)) :
    ∃ d₁ : ℕ, ∀ d : ℕ, d₁ ≤ d → m ≤ d → ((hilbertFunctionOf n P m d : ℕ) : ℚ) = P.eval (d : ℚ) := by
  obtain ⟨K, _, I, -, d₁, hd₁⟩ := hw
  refine ⟨d₁, fun d hd hm => ?_⟩
  have hlt : ¬ d < m := Nat.not_lt.mpr hm
  simp only [hilbertFunctionOf, hlt, ite_false]
  rw [← hd₁ d hd, Int.floor_natCast, Int.toNat_natCast]

theorem solution
    (S : Type) [CommRing S] {X : Scheme.{0}} (f : X ⟶ Spec (CommRingCat.of S))
    (𝓛X : X.Modules) (hX₁ : Scheme.Modules.IsInvertible 𝓛X) (hX₂ : Scheme.Modules.ClosedImmersionBySections 𝓛X f)
    (S' : Type) [CommRing S'] (s : Spec (CommRingCat.of S') ⟶ Spec (CommRingCat.of S))
    (ψ : S →+* S') (hs : s = Spec.map (CommRingCat.ofHom ψ))
    (Z : Scheme.{0}) (ι : Z ⟶ pullback f s) (hι : IsClosedImmersion ι) (hfl : Flat (ι ≫ pullback.snd f s))
    (hfp : LocallyOfFinitePresentation (ι ≫ pullback.snd f s)) :
    ∃ (J : Type) (_ : Fintype J) (r : J → S') (_ : Ideal.span (Set.range r) = ⊤) (Pj : J → Polynomial ℚ),
      ∀ (j : J) (k : Type) [Field k] [IsAlgClosed k] (sk : S' →+* k), IsUnit (sk (r j)) →
        ∃ d₀ : ℕ, ∀ d : ℕ, d₀ ≤ d →
          ((Scheme.Modules.geomFibreH0Finrank (ι ≫ pullback.snd f s)
            (Nat.rec (motive := fun _ => Z.Modules) (𝟙_ Z.Modules)
              (fun _ M => M ⊗ (Scheme.Modules.pullback (ι ≫ pullback.fst f s)).obj 𝓛X) d) k sk : ℕ) : ℚ) =
            (Pj j).eval (d : ℚ) := by
  classical

  obtain ⟨n, 𝔓, h𝔓⟩ := hX₂
  let : Algebra S S' := ψ.toAlgebra
  have sq : IsPullback (pullback.fst f s) (pullback.snd f s) f (Spec.map (CommRingCat.ofHom (algebraMap S S'))) := by
    rw [RingHom.algebraMap_toAlgebra, ← hs]
    exact IsPullback.of_hasPullback f s
  obtain ⟨𝔓', -, h₂, h₃⟩ := AlgebraicGeometry.Scheme.Modules.ProjPresentation.exists_baseChange_of_isPullback sq 𝔓
  have hj : IsClosedImmersion 𝔓'.toProj := MorphismProperty.of_isPullback h₃ h𝔓
  have hj₁ : 𝔓'.toProj ≫ ProjSpace.π S' n = pullback.snd f s := 𝔓'.toProj_π

  have := hι
  have hc : IsClosedImmersion (ι ≫ 𝔓'.toProj) := inferInstance
  have hfl' : Flat ((ι ≫ 𝔓'.toProj) ≫ ProjSpace.π S' n) := by rw [Category.assoc, hj₁]; exact hfl
  have hfp' : LocallyOfFinitePresentation ((ι ≫ 𝔓'.toProj) ≫ ProjSpace.π S' n) := by rw [Category.assoc, hj₁]; exact hfp

  obtain ⟨D₀, hD⟩ :=
    AlgebraicGeometry.HilbertFunctor.exists_uniform_cover_forall_geomFibre_ideal_eq_point_of_isClosedImmersion_of_flat_of_locallyOfFinitePresentation n
  obtain ⟨J, hJ, r, hspan, hcov⟩ := hD S' Z (ι ≫ 𝔓'.toProj) hc hfl' hfp'
  choose Pj hw hrest using hcov
  refine ⟨J, hJ, r, hspan, Pj, fun j k _ _ sk hu => ?_⟩
  let : Algebra S' k := sk.toAlgebra
  obtain ⟨q, Zk, ιk, e, hιk, he₁, he₂, hZk⟩ := hrest j (D₀ (Pj j)) le_rfl k (by rwa [RingHom.algebraMap_toAlgebra])

  have he₁' : IsPullback e (ιk ≫ ProjSpace.π k n) (ι ≫ pullback.snd f s) (Spec.map (CommRingCat.ofHom sk)) := by
    have : (ι ≫ 𝔓'.toProj) ≫ ProjSpace.π S' n = ι ≫ pullback.snd f s := by rw [Category.assoc, hj₁]
    rw [← this]
    exact he₁
  obtain ⟨d₀, hd₀⟩ :=
    AlgebraicGeometry.exists_forall_geomFibreH0Finrank_tensorPow_eq_hilbertFunctionOf_of_point_geomFibre_of_hom
      S f 𝓛X hX₁ 𝔓 S' s ψ hs Z ι 𝔓'.toProj hj₁ h₂ k sk (Pj j) (D₀ (Pj j)) q Zk ιk hιk e he₁'
      he₂.symm hZk
  obtain ⟨d₁, hd₁⟩ := AlgebraicGeometry.HilbertFunctor.cast_hilbertFunctionOf_eq_eval n (Pj j) (D₀ (Pj j)) (hw j)
  refine ⟨max (max d₀ d₁) (D₀ (Pj j)), fun d hd => ?_⟩
  rw [hd₀ d (by omega)]
  exact hd₁ d (by omega) (by omega)
end S_AlgebraicGeometry_exists_cover_forall_geomFibreH0Finrank_tensorPow_eq_eval_of_isClosedImmersion_of_flat_of_locallyOfFinitePresentation
end FermatProofs
section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian
open MonoidalCategory

theorem AlgebraicGeometry.exists_cover_forall_geomFibreH0Finrank_tensorPow_eq_eval_of_isClosedImmersion_of_flat_of_locallyOfFinitePresentation
    (S : Type) [CommRing S] {X : Scheme.{0}} (f : X ⟶ Spec (CommRingCat.of S))
    (𝓛X : X.Modules) (hX₁ : Scheme.Modules.IsInvertible 𝓛X) (hX₂ : Scheme.Modules.ClosedImmersionBySections 𝓛X f)
    (S' : Type) [CommRing S'] (s : Spec (CommRingCat.of S') ⟶ Spec (CommRingCat.of S))
    (ψ : S →+* S') (hs : s = Spec.map (CommRingCat.ofHom ψ))
    (Z : Scheme.{0}) (ι : Z ⟶ pullback f s) (hι : IsClosedImmersion ι) (hfl : Flat (ι ≫ pullback.snd f s))
    (hfp : LocallyOfFinitePresentation (ι ≫ pullback.snd f s)) :
    ∃ (J : Type) (_ : Fintype J) (r : J → S') (_ : Ideal.span (Set.range r) = ⊤) (Pj : J → Polynomial ℚ),
      ∀ (j : J) (k : Type) [Field k] [IsAlgClosed k] (sk : S' →+* k), IsUnit (sk (r j)) →
        ∃ d₀ : ℕ, ∀ d : ℕ, d₀ ≤ d →
          ((Scheme.Modules.geomFibreH0Finrank (ι ≫ pullback.snd f s)
            (Nat.rec (motive := fun _ => Z.Modules) (𝟙_ Z.Modules)
              (fun _ M => M ⊗ (Scheme.Modules.pullback (ι ≫ pullback.fst f s)).obj 𝓛X) d) k sk : ℕ) : ℚ) =
            (Pj j).eval (d : ℚ) := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_exists_cover_forall_geomFibreH0Finrank_tensorPow_eq_eval_of_isClosedImmersion_of_flat_of_locallyOfFinitePresentation.solution
end
