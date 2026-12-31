import Mathlib
import AnabelianGeometry.Foundations.Curves.GoodReduction.Defs

noncomputable section

namespace PadicSections
namespace G

open PadicSections.B PadicSections.V

def UnramifiedLTowerHasGoodReduction : Prop :=
  ∀ (E : Type) [Field E] (O : ValuationSubring E) (F : Type) [Field F] [Algebra E F]
    (Fb : Type) [Field Fb] [Algebra (IsLocalRing.ResidueField O) Fb] (S : Set (HPlace E F))
    (l : ℕ), IsClosedEquicharRankOneValuedField E O → l.Prime → ((l : IsLocalRing.ResidueField O) ≠ 0) →
    ∀ (R : GoodReductionWithPlaces E O F Fb S)
      (F' : Type) [Field F'] [Algebra F F'] [Algebra E F'] [IsScalarTower E F F']
      [FiniteDimensional F F'] [IsGalois F F'], (∃ a : ℕ, Module.finrank F F' = l ^ a) →
      IsUnramifiedOffPlaces S F' →
      ∃ (Fb' : Type) (_ : Field Fb') (_ : Algebra Fb Fb')
        (_ : Algebra (IsLocalRing.ResidueField O) Fb')
        (_ : IsScalarTower (IsLocalRing.ResidueField O) Fb Fb'),
      ∃ R' : GoodReductionWithPlaces E O F' Fb' (PlacesOverSet S),
        R'.Gr.A.comap (algebraMap F F') = R.Gr.A ∧
        (∀ (P' : HPlace E F') (W' : HPlace (IsLocalRing.ResidueField O) Fb') (P : HPlace E F)
          (W : HPlace (IsLocalRing.ResidueField O) Fb), P.1 = P'.1.comap (algebraMap F F') →
          W.1 = W'.1.comap (algebraMap Fb Fb') → R'.Gr.RedAt P' W' → R.Gr.RedAt P W) ∧
          R'.redSet = PlacesOverSet R.redSet ∧
        (∀ B : ValuationSubring F', B.comap (algebraMap F F') = R.Gr.A → B = R'.Gr.A) ∧
        (∀ a : F, a ∈ R.Gr.A → R'.Gr.red (algebraMap F F' a) = algebraMap Fb Fb' (R.Gr.red a)) ∧
        FiniteDimensional Fb Fb' ∧ IsGalois Fb Fb' ∧
        Module.finrank Fb Fb' = Module.finrank F F' ∧ IsUnramifiedOffPlaces R.redSet Fb' ∧
        ∃ φ : (F' ≃ₐ[F] F') ≃* (Fb' ≃ₐ[Fb] Fb'),
          ∀ (σ : F' ≃ₐ[F] F') (a : F'), a ∈ R'.Gr.A → R'.Gr.red (σ a) = φ σ (R'.Gr.red a)

def UnramifiedLTowerLifts : Prop :=
  ∀ (E : Type) [Field E] (O : ValuationSubring E) (F : Type) [Field F] [Algebra E F]
    (Fb : Type) [Field Fb] [Algebra (IsLocalRing.ResidueField O) Fb] (S : Set (HPlace E F))
    (l : ℕ), IsClosedEquicharRankOneValuedField E O → l.Prime → ((l : IsLocalRing.ResidueField O) ≠ 0) →
    ∀ (R : GoodReductionWithPlaces E O F Fb S)
      (Fb' : Type) [Field Fb'] [Algebra Fb Fb'] [Algebra (IsLocalRing.ResidueField O) Fb']
      [IsScalarTower (IsLocalRing.ResidueField O) Fb Fb']
      [FiniteDimensional Fb Fb'] [IsGalois Fb Fb'], (∃ a : ℕ, Module.finrank Fb Fb' = l ^ a) →
      IsUnramifiedOffPlaces R.redSet Fb' →
      ∃ (F' : Type) (_ : Field F') (_ : Algebra F F') (_ : Algebra E F')
        (_ : IsScalarTower E F F'),
        FiniteDimensional F F' ∧ IsGalois F F' ∧ Module.finrank F F' = Module.finrank Fb Fb' ∧
        IsUnramifiedOffPlaces S F' ∧
        ∃ R' : GoodReductionWithPlaces E O F' Fb' (PlacesOverSet S),
          R'.Gr.A.comap (algebraMap F F') = R.Gr.A ∧
        (∀ (P' : HPlace E F') (W' : HPlace (IsLocalRing.ResidueField O) Fb') (P : HPlace E F)
          (W : HPlace (IsLocalRing.ResidueField O) Fb), P.1 = P'.1.comap (algebraMap F F') →
          W.1 = W'.1.comap (algebraMap Fb Fb') → R'.Gr.RedAt P' W' → R.Gr.RedAt P W) ∧
          R'.redSet = PlacesOverSet R.redSet ∧
          ∀ a : F, a ∈ R.Gr.A → R'.Gr.red (algebraMap F F' a) = algebraMap Fb Fb' (R.Gr.red a)


end G
end PadicSections
