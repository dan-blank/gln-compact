import AnabelianGeometry.ProPGrothendieckConjecture.Statement

noncomputable section
namespace ProPGrothendieck.FourPuncturedLine
open IntermediateField
section
variable (p : ℕ) [Fact p.Prime] {Ω : Type} [Field Ω] [Algebra ℚ Ω] (t : Ω) (S : Subgroup (Ω ≃ₐ[ℚ⟮t⟯] Ω))
def ThricePuncturedProPKernel : Subgroup (Ω ≃ₐ[ℚ⟮t⟯] Ω) := (MaxProPUnramifiedKernel ℚ⟮t⟯ {V | V.valuation (AdjoinSimple.gen ℚ t * (1 - AdjoinSimple.gen ℚ t)) ≠ 1} p).map (Ge ℚ⟮t⟯).subtype
variable {p} (V : ValuationSubring Ω) (e : V →+* PadicAlgCl p)
end
variable (p : ℕ) [Fact p.Prime]
end ProPGrothendieck.FourPuncturedLine
