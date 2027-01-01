import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.FramedPolarised.IdealOfThetaAdapted
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.Immersions.ClosedVanishingLocusFinitePresentation
namespace FermatProofs.S_AlgebraicGeometry_FramedPolarisedAbelianScheme_exists_isClosedImmersion_iff_isThetaAdapted


attribute [local instance] MvPolynomial.gradedAlgebra

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian AlgebraicGeometry.Polarisation
open scoped BigOperators TensorProduct

theorem solution
    (g N n : ℕ) (δ : Fin g → ℕ) [hδ : ∀ i, NeZero (δ i)] (hδd : ∏ i, δ i = N + 1)
    (e : Fin (N + 1) ≃ ((i : Fin g) → ZMod (δ i)))
    (hn : 3 ≤ n) (B : Type) [CommRing B] (hn' : IsUnit ((n : ℕ) : B)) (hd : IsUnit ((N + 1 : ℕ) : B))
    (ζ : B) (hζ : ζ ^ (N + 1) = 1) (hζu : ∀ j : ℕ, 0 < j → j < N + 1 → IsUnit (1 - ζ ^ j))
    (H : Scheme.{0}) (πH : H ⟶ Spec (CommRingCat.of B))
    (ptH : ∀ (S : Type) [CommRing S] (s : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of B)),
      FramedPolarisedAbelianScheme g N n S → SchemeHomOver s πH)
    (hH : FramedPolarisedAbelianScheme.IsFineModuli g N n H πH ptH)
    (hsep : IsSeparated πH) (hqc : QuasiCompact πH) (hfp : LocallyOfFinitePresentation πH)
    (hAF : ∀ F : Finset H, ∃ U : H.Opens, IsAffineOpen U ∧ ∀ x ∈ F, x ∈ U)
    (hQP : (∃ (qpm : ℕ) (qpι : H ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin (qpm + 1)) B)), IsImmersion qpι ∧ qpι ≫ ProjSpace.π B qpm = πH)) :
    ∃ (Hθ : Scheme.{0}) (ι : Hθ ⟶ H), IsClosedImmersion ι ∧ LocallyOfFinitePresentation ι ∧
      ∀ (S : Type) [CommRing S] (s : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of B))
        (X : FramedPolarisedAbelianScheme g N n S),
        X.IsThetaAdapted δ e ↔ ∃ y : Spec (CommRingCat.of S) ⟶ Hθ, y ≫ ι = (ptH S s X).1 := by
  classical
  obtain ⟨I, hIfg, hIiso, hIpb, hIiff⟩ := AlgebraicGeometry.FramedPolarisedAbelianScheme.exists_ideal_fg_isThetaAdapted_iff_eq_bot g N n δ hδd e B hd ζ hζ hζu

  have hch : ∀ (R : Type) [CommRing R] (t : Spec (CommRingCat.of R) ⟶ H),
      ∃ X : FramedPolarisedAbelianScheme g N n R, ptH R (t ≫ πH) X = ⟨t, rfl⟩ :=
    fun R _ t => hH.pt_surjective R (t ≫ πH) ⟨t, rfl⟩
  let J : ∀ (R : Type) [CommRing R], (Spec (CommRingCat.of R) ⟶ H) → Ideal R :=
    fun R _ t => I R (t ≫ πH) (hch R t).choose

  have hJ_eq : ∀ (R : Type) [CommRing R] (t : Spec (CommRingCat.of R) ⟶ H) (X : FramedPolarisedAbelianScheme g N n R),
      (ptH R (t ≫ πH) X).1 = t → J R t = I R (t ≫ πH) X := by
    intro R _ t X hX
    show I R (t ≫ πH) (hch R t).choose = I R (t ≫ πH) X
    apply hIiso
    apply hH.pt_injective R (t ≫ πH)
    rw [(hch R t).choose_spec]
    exact Subtype.ext hX.symm

  have hJ : ∀ (R R' : Type) [CommRing R] [CommRing R'] (ψ : R →+* R') (t : Spec (CommRingCat.of R) ⟶ H),
      J R' (Spec.map (CommRingCat.ofHom ψ) ≫ t) = (J R t).map ψ := by
    intro R R' _ _ ψ t
    obtain ⟨X', hX'⟩ := AlgebraicGeometry.FramedPolarisedAbelianScheme.exists_framedPolarised_isPullback ψ (hch R t).choose
    have hs : Spec.map (CommRingCat.ofHom ψ) ≫ (t ≫ πH) = (Spec.map (CommRingCat.ofHom ψ) ≫ t) ≫ πH :=
      (Category.assoc _ _ _).symm
    have h1 := hH.pt_pullback R R' ψ (t ≫ πH) ((Spec.map (CommRingCat.ofHom ψ) ≫ t) ≫ πH) hs _ X' hX'
    rw [(hch R t).choose_spec] at h1
    rw [hJ_eq R' (Spec.map (CommRingCat.ofHom ψ) ≫ t) X' h1]
    exact hIpb R R' ψ (t ≫ πH) _ hs _ X' hX'
  have hJfg : ∀ (R : Type) [CommRing R] (t : Spec (CommRingCat.of R) ⟶ H), (J R t).FG :=
    fun R _ t => hIfg R (t ≫ πH) _
  obtain ⟨Z, ι, hcl, hlfp, hZ⟩ := AlgebraicGeometry.Scheme.exists_isClosedImmersion_locallyOfFinitePresentation_forall_exists_comp_eq_iff_ideal_eq_bot H J hJ hJfg
  refine ⟨Z, ι, hcl, hlfp, fun S _ s X => ?_⟩
  rcases hpt : ptH S s X with ⟨t, ht⟩
  subst ht
  rw [hIiff S (t ≫ πH) X, ← hJ_eq S t X (by rw [hpt]), ← hZ S t]
end S_AlgebraicGeometry_FramedPolarisedAbelianScheme_exists_isClosedImmersion_iff_isThetaAdapted
end FermatProofs
section


attribute [local instance] MvPolynomial.gradedAlgebra

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian AlgebraicGeometry.Polarisation
open scoped BigOperators TensorProduct

theorem AlgebraicGeometry.FramedPolarisedAbelianScheme.exists_isClosedImmersion_iff_isThetaAdapted
    (g N n : ℕ) (δ : Fin g → ℕ) [hδ : ∀ i, NeZero (δ i)] (hδd : ∏ i, δ i = N + 1)
    (e : Fin (N + 1) ≃ ((i : Fin g) → ZMod (δ i)))
    (hn : 3 ≤ n) (B : Type) [CommRing B] (hn' : IsUnit ((n : ℕ) : B)) (hd : IsUnit ((N + 1 : ℕ) : B))
    (ζ : B) (hζ : ζ ^ (N + 1) = 1) (hζu : ∀ j : ℕ, 0 < j → j < N + 1 → IsUnit (1 - ζ ^ j))
    (H : Scheme.{0}) (πH : H ⟶ Spec (CommRingCat.of B))
    (ptH : ∀ (S : Type) [CommRing S] (s : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of B)),
      FramedPolarisedAbelianScheme g N n S → SchemeHomOver s πH)
    (hH : FramedPolarisedAbelianScheme.IsFineModuli g N n H πH ptH)
    (hsep : IsSeparated πH) (hqc : QuasiCompact πH) (hfp : LocallyOfFinitePresentation πH)
    (hAF : ∀ F : Finset H, ∃ U : H.Opens, IsAffineOpen U ∧ ∀ x ∈ F, x ∈ U)
    (hQP : (∃ (qpm : ℕ) (qpι : H ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin (qpm + 1)) B)), IsImmersion qpι ∧ qpι ≫ ProjSpace.π B qpm = πH)) :
    ∃ (Hθ : Scheme.{0}) (ι : Hθ ⟶ H), IsClosedImmersion ι ∧ LocallyOfFinitePresentation ι ∧
      ∀ (S : Type) [CommRing S] (s : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of B))
        (X : FramedPolarisedAbelianScheme g N n S),
        X.IsThetaAdapted δ e ↔ ∃ y : Spec (CommRingCat.of S) ⟶ Hθ, y ≫ ι = (ptH S s X).1 := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_FramedPolarisedAbelianScheme_exists_isClosedImmersion_iff_isThetaAdapted.solution
end
