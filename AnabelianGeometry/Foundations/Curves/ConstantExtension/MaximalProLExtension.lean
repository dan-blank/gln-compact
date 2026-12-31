import Mathlib
import AnabelianGeometry.Foundations.Curves.ConstantExtension.Defs
import AnabelianGeometry.Foundations.FundamentalGroups.GenericTower.Basic
import AnabelianGeometry.Foundations.Statements.ProLReconstruction.HyperbolicCurves
import AnabelianGeometry.Foundations.Curves.ConstantField.Main
import AnabelianGeometry.Foundations.Curves.ConstantField.AlgebraicClosure

noncomputable section

namespace PadicSections
namespace G

open B ConstantElementsSubfield ConstantsAlgebraicClosure

theorem exists_constant_pow_card_pow_eq_self (ka K : Type) [Field ka] [Finite ka] [Field K] [Algebra ka K]
    (c : closureConstantSubfield ka K) : ∃ n : ℕ, 1 ≤ n ∧ (c : AlgebraicClosure K) ^ (Nat.card ka ^ n) = c := by
  have := charP_algebraicClosure_ringChar (ka := ka) (K := K)
  have h : closureConstantSubfield ka K ≤ cSub ka (AlgebraicClosure K) := Subfield.closure_le.2 (fun x hx => hx)
  exact h c.2

end G
end PadicSections

end
