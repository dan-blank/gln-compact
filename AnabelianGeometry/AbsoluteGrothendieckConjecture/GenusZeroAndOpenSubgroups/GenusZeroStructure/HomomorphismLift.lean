import AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusZeroAndOpenSubgroups.IntermediateStatements
import AnabelianGeometry.AbsoluteGrothendieckConjecture.PuncturedSurfaceWeights.Main
import AnabelianGeometry.AbsoluteGrothendieckConjecture.SecondMomentCircles.SupportOnEigenvectors.HomomorphismsFromGenerators

namespace AbsoluteGrothendieck.GenusZeroAndOpenSubgroups.GenusZeroStructure
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules AbsoluteGrothendieck.ScaledProcyclicMoments AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.SenOperatorClosedSurface AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights
open AbsoluteGrothendieck.ProcyclicUniformWeights.OrthogonalProcyclicFiniteness₂ AbsoluteGrothendieck.SecondMomentDistributions.MM AbsoluteGrothendieck.ProcyclicUniformWeights.UniformWeights₂
noncomputable section
variable (p : ℕ) [Fact p.Prime]

section
variable {F : Type} [Group F] [TopologicalSpace F]

def z0_L {l : F → ℤ_[p]} (hl : IsHom p ⊤ l) : F →* Multiplicative ℤ_[p] where
  toFun z := Multiplicative.ofAdd (l z)
  map_one' := by simp [isHom_map_one₂ p hl]
  map_mul' y y' := by rw [hl.2 y trivial y' trivial, ofAdd_add]

theorem z0_cont {l : F → ℤ_[p]} (hl : IsHom p ⊤ l) : Continuous l := by
  have := hl.1
  rwa [Subgroup.coe_top, continuousOn_univ] at this

theorem z0_conj {l : F → ℤ_[p]} (hl : IsHom p ⊤ l) (t y : F) : l (t * y * t⁻¹) = l y := by
  rw [hl.2 _ trivial _ trivial, hl.2 _ trivial _ trivial, isHom_map_inv₃ p hl trivial]; ring

variable [IsTopologicalGroup F]

variable [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F]

end

end
end AbsoluteGrothendieck.GenusZeroAndOpenSubgroups.GenusZeroStructure
