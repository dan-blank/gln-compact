import ArtinConjecture.AllFields.RigidSpaces.FFinite

set_option autoImplicit false

namespace ArtinAllFieldsProofs.RTangent1

open IsLocalRing

def Fr (_p : ℕ) (R : Type) : Type := R

namespace Fr

variable (p : ℕ) (R : Type) [CommRing R]

instance instCommRing : CommRing (Fr p R) := inferInstanceAs (CommRing R)
instance instIsDomain [IsDomain R] : IsDomain (Fr p R) := inferInstanceAs (IsDomain R)
instance instIsLocalRing [IsLocalRing R] : IsLocalRing (Fr p R) := inferInstanceAs (IsLocalRing R)

def mk (x : R) : Fr p R := x

def val (x : Fr p R) : R := x

theorem val_mul (x y : Fr p R) : val p R (x * y) = val p R x * val p R y := rfl

variable [Fact p.Prime] [CharP R p]

instance instAlgebra : Algebra (Fr p R) R := (frobenius R p).toAlgebra

instance [IsLocalRing R] : IsLocalHom (algebraMap (Fr p R) R) :=
  ⟨fun x hx => (isUnit_pow_iff (Fact.out : p.Prime).ne_zero).mp hx⟩

end Fr
