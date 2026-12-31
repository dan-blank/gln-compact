import AnabelianGeometry.Foundations.MagnusExpansion.FreeGroupStatement

namespace PadicSections
namespace MagnusFiltration

def freeMonoidWordWeight {X : Type} (wt : X → ℕ) (w : FreeMonoid X) : ℕ := (w.toList.map wt).sum

noncomputable def coef {X : Type} (P : FreeAlgebra ℤ X) (w : FreeMonoid X) : ℤ :=
  (FreeAlgebra.equivMonoidAlgebraFreeMonoid P).coeff w

def word (R : Type) [CommSemiring R] {X : Type} (w : FreeMonoid X) : FreeAlgebra R X :=
  (w.toList.map (FreeAlgebra.ι R)).prod

noncomputable def hpr (p : ℕ) {X : Type} (n : ℕ) :
    FreeAlgebra (ZMod p) X →ₗ[ZMod p] FreeAlgebra (ZMod p) X :=
  (FreeAlgebra.basisFreeMonoid (ZMod p) X).constr (ZMod p) fun w =>
    if w.toList.length = n then FreeAlgebra.basisFreeMonoid (ZMod p) X w else 0

def TruncatedEqIffDvd : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (X : Type) (wt : X → ℕ) (n : ℕ) (P Q : FreeAlgebra ℤ X),
    RingQuot.mkRingHom (TruncRel p wt n) P = RingQuot.mkRingHom (TruncRel p wt n) Q ↔
      ∀ w, (p : ℤ) ^ (n - freeMonoidWordWeight wt w) ∣ coef (P - Q) w

end MagnusFiltration
end PadicSections
