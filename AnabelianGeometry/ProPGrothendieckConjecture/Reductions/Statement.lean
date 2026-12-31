import AnabelianGeometry.ProPGrothendieckConjecture.Statement

noncomputable section
namespace ProPGrothendieck.ProTwoSectionsEllipticCurve
open IntermediateField
section
variable {Ω : Type} [Field Ω] [Algebra ℚ Ω] (x y : Ω)
abbrev AuxiliaryObject₇ := Ω ≃ₐ[ℚ⟮x, y⟯] Ω
variable {x y} (S N : Subgroup (AuxiliaryObject₇ x y)) (V : ValuationSubring Ω)
end
end ProPGrothendieck.ProTwoSectionsEllipticCurve
