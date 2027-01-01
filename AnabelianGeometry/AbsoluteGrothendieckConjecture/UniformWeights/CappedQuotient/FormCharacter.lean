import AnabelianGeometry.AbsoluteGrothendieckConjecture.ThickLeaves.Defs
import AnabelianGeometry.AbsoluteGrothendieckConjecture.OpenSubgroups.IntermediateStatements
import AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusBound.Statement
import AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceWeights.UniformWeights.FormMultiplier
import AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusZeroAndOpenSubgroups.EquivariantQuotient.MarkedSystems

namespace AbsoluteGrothendieck.UniformWeights.CapQ
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentDistributions.MM AbsoluteGrothendieck.SecondMomentModules AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.SenOperatorClosedSurface
  AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.GenusZeroAndOpenSubgroups.EquivariantQuotient
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem isPGroup_multiplicative_zmod_pow₅ (k : ℕ) : IsPGroup p (Multiplicative (ZMod (p ^ k))) := by
  apply IsPGroup.of_card (n := k)
  rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]

theorem heisenberg_conj_central {k : ℕ} (u : heisenbergZModPow₂ p k) (w : ZMod (p ^ k)) :
    u * (⟨0, 0, w⟩ : heisenbergZModPow₂ p k) * u⁻¹ = ⟨0, 0, w⟩ := by
  ext <;> simp <;> ring

end
end AbsoluteGrothendieck.UniformWeights.CapQ
