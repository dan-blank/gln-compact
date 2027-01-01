import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.FramedPolarised.IdealOfThetaAdaptedPullback
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.FramedPolarised.PullbackIdentity
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.FramedPolarised.PullbackComposition
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.FramedPolarised.IsoOfPullback
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.FramedPolarised.IsoSymmetric
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.FramedPolarised.ThetaAdaptedOfIso
namespace FermatProofs.S_AlgebraicGeometry_FramedPolarisedAbelianScheme_exists_ideal_fg_isThetaAdapted_iff_eq_bot


attribute [local instance] MvPolynomial.gradedAlgebra

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian AlgebraicGeometry.Polarisation
open scoped BigOperators TensorProduct

namespace IdealEqOfMapEqBot

theorem ideal_eq_of_forall_map_eq_bot_iff {S : Type} [CommRing S] (J₁ J₂ : Ideal S)
    (h : ∀ (T : Type) [CommRing T] (ψ : S →+* T), J₁.map ψ = ⊥ ↔ J₂.map ψ = ⊥) : J₁ = J₂ := by
  apply le_antisymm
  · have := (h (S ⧸ J₂) (Ideal.Quotient.mk J₂)).mpr (by rw [Ideal.map_eq_bot_iff_le_ker, Ideal.mk_ker])
    rwa [Ideal.map_eq_bot_iff_le_ker, Ideal.mk_ker] at this
  · have := (h (S ⧸ J₁) (Ideal.Quotient.mk J₁)).mp (by rw [Ideal.map_eq_bot_iff_le_ker, Ideal.mk_ker])
    rwa [Ideal.map_eq_bot_iff_le_ker, Ideal.mk_ker] at this

end IdealEqOfMapEqBot

theorem solution
    (g N n : ℕ) (δ : Fin g → ℕ) [hδ : ∀ i, NeZero (δ i)] (hδd : ∏ i, δ i = N + 1)
    (e : Fin (N + 1) ≃ ((i : Fin g) → ZMod (δ i)))
    (B : Type) [CommRing B] (hd : IsUnit ((N + 1 : ℕ) : B))
    (ζ : B) (hζ : ζ ^ (N + 1) = 1) (hζu : ∀ j : ℕ, 0 < j → j < N + 1 → IsUnit (1 - ζ ^ j)) :
    ∃ I : ∀ (S : Type) [CommRing S], (Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of B)) →
        FramedPolarisedAbelianScheme g N n S → Ideal S,
      (∀ (S : Type) [CommRing S] (s : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of B))
          (X : FramedPolarisedAbelianScheme g N n S), (I S s X).FG) ∧
      (∀ (S : Type) [CommRing S] (s : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of B))
          (X X' : FramedPolarisedAbelianScheme g N n S),
          FramedPolarisedAbelianScheme.Iso X X' → I S s X = I S s X') ∧
      (∀ (S S' : Type) [CommRing S] [CommRing S'] (φ : S →+* S')
          (s : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of B)) (s' : Spec (CommRingCat.of S') ⟶ Spec (CommRingCat.of B)),
          Spec.map (CommRingCat.ofHom φ) ≫ s = s' →
          ∀ (X : FramedPolarisedAbelianScheme g N n S) (X' : FramedPolarisedAbelianScheme g N n S'),
          FramedPolarisedAbelianScheme.IsPullback φ X X' → I S' s' X' = (I S s X).map φ) ∧
      (∀ (S : Type) [CommRing S] (s : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of B))
          (X : FramedPolarisedAbelianScheme g N n S), X.IsThetaAdapted δ e ↔ I S s X = ⊥) := by
  classical

  let ρ : ∀ (S : Type) [CommRing S], (Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of B)) → (B →+* S) :=
    fun S _ s => (Spec.preimage s).hom
  have hρζ : ∀ (S : Type) [CommRing S] (s : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of B)), (ρ S s ζ) ^ (N + 1) = 1 := by
    intro S _ s; rw [← map_pow, hζ, map_one]
  have hρζu : ∀ (S : Type) [CommRing S] (s : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of B)),
      ∀ j : ℕ, 0 < j → j < N + 1 → IsUnit (1 - (ρ S s ζ) ^ j) := by
    intro S _ s j hj hj'; have := (hζu j hj hj').map (ρ S s); simpa using this

  have hJ := fun (S : Type) [CommRing S] (s : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of B))
      (X : FramedPolarisedAbelianScheme g N n S) => AlgebraicGeometry.FramedPolarisedAbelianScheme.exists_ideal_fg_forall_isPullback_isThetaAdapted_iff_map_eq_bot δ e (ρ S s ζ) (hρζ S s) (hρζu S s) X
  refine ⟨fun S _ s X => (hJ S s X).choose, fun S _ s X => (hJ S s X).choose_spec.1, ?_, ?_, ?_⟩
  ·
    intro S _ s X X' hXX'
    apply IdealEqOfMapEqBot.ideal_eq_of_forall_map_eq_bot_iff
    intro T _ ψ
    obtain ⟨Y, hY⟩ := AlgebraicGeometry.FramedPolarisedAbelianScheme.exists_framedPolarised_isPullback ψ X
    obtain ⟨Y', hY'⟩ := AlgebraicGeometry.FramedPolarisedAbelianScheme.exists_framedPolarised_isPullback ψ X'
    have hYY' := AlgebraicGeometry.FramedPolarisedAbelianScheme.iso_of_iso_of_isPullback_of_isPullback ψ X X' Y Y' hXX' hY hY'
    rw [← (hJ S s X).choose_spec.2 T ψ Y hY, ← (hJ S s X').choose_spec.2 T ψ Y' hY']
    exact ⟨AlgebraicGeometry.FramedPolarisedAbelianScheme.isThetaAdapted_of_iso δ e Y Y' hYY', AlgebraicGeometry.FramedPolarisedAbelianScheme.isThetaAdapted_of_iso δ e Y' Y (AlgebraicGeometry.FramedPolarisedAbelianScheme.iso_symm Y Y' hYY')⟩
  ·
    intro S S' _ _ φ s s' hs X X' hXX'
    apply IdealEqOfMapEqBot.ideal_eq_of_forall_map_eq_bot_iff
    intro T _ ψ
    obtain ⟨Y, hY⟩ := AlgebraicGeometry.FramedPolarisedAbelianScheme.exists_framedPolarised_isPullback ψ X'
    have hY2 := AlgebraicGeometry.FramedPolarisedAbelianScheme.isPullback_comp φ ψ X X' Y hXX' hY
    rw [← (hJ S' s' X').choose_spec.2 T ψ Y hY, Ideal.map_map, ← (hJ S s X).choose_spec.2 T (ψ.comp φ) Y hY2]
  ·
    intro S _ s X
    have := (hJ S s X).choose_spec.2 S (RingHom.id S) X (AlgebraicGeometry.FramedPolarisedAbelianScheme.isPullback_id X)
    rw [Ideal.map_id] at this
    exact this
end S_AlgebraicGeometry_FramedPolarisedAbelianScheme_exists_ideal_fg_isThetaAdapted_iff_eq_bot
end FermatProofs
section


attribute [local instance] MvPolynomial.gradedAlgebra

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian AlgebraicGeometry.Polarisation
open scoped BigOperators TensorProduct

theorem AlgebraicGeometry.FramedPolarisedAbelianScheme.exists_ideal_fg_isThetaAdapted_iff_eq_bot
    (g N n : ℕ) (δ : Fin g → ℕ) [hδ : ∀ i, NeZero (δ i)] (hδd : ∏ i, δ i = N + 1)
    (e : Fin (N + 1) ≃ ((i : Fin g) → ZMod (δ i)))
    (B : Type) [CommRing B] (hd : IsUnit ((N + 1 : ℕ) : B))
    (ζ : B) (hζ : ζ ^ (N + 1) = 1) (hζu : ∀ j : ℕ, 0 < j → j < N + 1 → IsUnit (1 - ζ ^ j)) :
    ∃ I : ∀ (S : Type) [CommRing S], (Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of B)) →
        FramedPolarisedAbelianScheme g N n S → Ideal S,
      (∀ (S : Type) [CommRing S] (s : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of B))
          (X : FramedPolarisedAbelianScheme g N n S), (I S s X).FG) ∧
      (∀ (S : Type) [CommRing S] (s : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of B))
          (X X' : FramedPolarisedAbelianScheme g N n S),
          FramedPolarisedAbelianScheme.Iso X X' → I S s X = I S s X') ∧
      (∀ (S S' : Type) [CommRing S] [CommRing S'] (φ : S →+* S')
          (s : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of B)) (s' : Spec (CommRingCat.of S') ⟶ Spec (CommRingCat.of B)),
          Spec.map (CommRingCat.ofHom φ) ≫ s = s' →
          ∀ (X : FramedPolarisedAbelianScheme g N n S) (X' : FramedPolarisedAbelianScheme g N n S'),
          FramedPolarisedAbelianScheme.IsPullback φ X X' → I S' s' X' = (I S s X).map φ) ∧
      (∀ (S : Type) [CommRing S] (s : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of B))
          (X : FramedPolarisedAbelianScheme g N n S), X.IsThetaAdapted δ e ↔ I S s X = ⊥) := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_FramedPolarisedAbelianScheme_exists_ideal_fg_isThetaAdapted_iff_eq_bot.solution
end
