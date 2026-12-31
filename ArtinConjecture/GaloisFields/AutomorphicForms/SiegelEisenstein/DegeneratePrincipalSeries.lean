import Mathlib
import ArtinConjecture.GaloisFields.Statements.WeilRepresentation.Defs
set_option autoImplicit false
noncomputable section
namespace ArtinGalois.TEis
open Matrix ArtinGalois.UnitaryWeilRepresentation

variable {A : Type} [CommRing A] (c : A ≃+* A) {N : ℕ}

def InP (g : GL (Fin N ⊕ Fin N) A) : Prop := g ∈ DoubledUnitaryGroup c N ∧ g.1.toBlocks₂₁ = 0

end ArtinGalois.TEis
