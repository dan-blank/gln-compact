import Mathlib

namespace PadicSections
namespace G

open Finset

def HasseDavenportLifting : Prop :=
  ∀ (F F' R : Type) [Field F] [Fintype F] [Field F'] [Fintype F'] [Algebra F F']
    [CommRing R] [IsDomain R] (χ : MulChar F R) (ψ : AddChar F R), ψ ≠ 1 →
    -gaussSum (MulChar.ofUnitHom (χ.toUnitHom.comp (Units.map (Algebra.norm F (S := F')))))
        (ψ.compAddMonoidHom (Algebra.trace F F').toAddMonoidHom) =
      (-gaussSum χ ψ) ^ Module.finrank F F'

end G
end PadicSections
