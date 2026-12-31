import AnabelianGeometry.ProPGrothendieckConjecture.MarkedLine.Specialization

noncomputable section
namespace ProPGrothendieck.MarkedLine
open IntermediateField
theorem cm_lt {A B : Type} [Field A] [Field B] (f : A →+* B) (V : ValuationSubring B) (y : A) : (V.comap f).valuation y < 1 ↔ V.valuation (f y) < 1 := by simp [FinitelyGeneratedFields.valuation_lt_one_iff_eq_zero_or_inv_not_mem₁₂]
end ProPGrothendieck.MarkedLine
