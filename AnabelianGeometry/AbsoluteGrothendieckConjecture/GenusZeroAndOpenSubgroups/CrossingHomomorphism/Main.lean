import AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusZeroAndOpenSubgroups.IntermediateStatements
import AnabelianGeometry.AbsoluteGrothendieckConjecture.PuncturedSurfaceWeights.SharpCount.ReducedTree
import AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceWeights.OrthogonalProcyclicFiniteness.CrossedMaps.Main

namespace AbsoluteGrothendieck.GenusZeroAndOpenSubgroups.CrossingHomomorphism
open AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.ProcyclicUniformWeights.OrthogonalProcyclicFiniteness₂
noncomputable section
variable (p : ℕ) [Fact p.Prime]

section
variable {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] {k : ℕ} (c : Fin k → F)

theorem unit_ind_apply (i : Fin k) (e : procyclicCosetSpace c) : edgeOrbitIndicator p c i e = if e.1 = i then 1 else 0 := rfl

theorem unit_ind_inv (i : Fin k) (x : F) :
    LocallyConstant.comap (smulContinuousMap (X := procyclicCosetSpace c) x) (edgeOrbitIndicator p c i) = edgeOrbitIndicator p c i := by
  ext e
  rfl

theorem unit_bd_ind (m : measureModP p (procyclicCosetSpace c)) (x : F) (i : Fin k) : measureCoboundary p m x (edgeOrbitIndicator p c i) = 0 := by
  show m (edgeOrbitIndicator p c i) - m (LocallyConstant.comap (smulContinuousMap (X := procyclicCosetSpace c) x) (edgeOrbitIndicator p c i)) = 0
  rw [unit_ind_inv, sub_self]

theorem proj_edgeOrbitIndicator_eq_ite (μ : measureModP p (procyclicCosetSpace c)) (i s : Fin k) :
    measureOrbitPart p c i μ (edgeOrbitIndicator p c s) = if i = s then μ (edgeOrbitIndicator p c s) else 0 := by
  show μ (edgeOrbitIndicator p c i * edgeOrbitIndicator p c s) = _
  split_ifs with h
  · subst h
    congr 1
    ext e
    show edgeOrbitIndicator p c i e * edgeOrbitIndicator p c i e = edgeOrbitIndicator p c i e
    rw [unit_ind_apply]
    split_ifs <;> simp
  · have e0 : edgeOrbitIndicator p c i * edgeOrbitIndicator p c s = 0 := by
      ext e
      show edgeOrbitIndicator p c i e * edgeOrbitIndicator p c s e = 0
      rw [unit_ind_apply, unit_ind_apply]
      split_ifs with h1 h2 <;> simp_all
    rw [e0, map_zero]
end

end
end AbsoluteGrothendieck.GenusZeroAndOpenSubgroups.CrossingHomomorphism
