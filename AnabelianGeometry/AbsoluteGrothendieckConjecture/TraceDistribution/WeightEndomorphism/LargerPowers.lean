import AnabelianGeometry.AbsoluteGrothendieckConjecture.TraceDistribution.Statements.IntermediateStatements

namespace AbsoluteGrothendieck.SecondMomentModules
open Polynomial AbsoluteGrothendieck.SecondMomentDistributions
noncomputable section
variable (p : ℕ) [Fact p.Prime]

section Group
variable {F : Type} [Group F] [TopologicalSpace F]

theorem weightEnd_isHom_smul (V : Subgroup F) (a : ℤ_[p]) (l : F → ℤ_[p]) (h : IsHom p V l) :
    IsHom p V (a • l) :=
  ⟨continuousOn_const.mul h.1, fun x hx y hy => by
    simp only [Pi.smul_apply, smul_eq_mul, h.2 x hx y hy]; ring⟩

end Group

end
end AbsoluteGrothendieck.SecondMomentModules
