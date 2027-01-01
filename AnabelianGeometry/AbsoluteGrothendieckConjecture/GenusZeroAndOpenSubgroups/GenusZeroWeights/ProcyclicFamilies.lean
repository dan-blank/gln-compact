import AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusZeroAndOpenSubgroups.IntermediateStatements
import AnabelianGeometry.AbsoluteGrothendieckConjecture.PuncturedSurfaceWeights.Main

namespace AbsoluteGrothendieck.GenusZeroAndOpenSubgroups.LaminarFamilyFunctions
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules AbsoluteGrothendieck.ScaledProcyclicMoments AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.SenOperatorClosedSurface AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights
noncomputable section
variable (p : ℕ) [Fact p.Prime]

section
variable {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F]
  [T2Space F] [TotallyDisconnectedSpace F] {g n : ℕ} {α β : Fin g → F} {x : Fin n → F}

theorem fin0_hom (hM : MarkSys p α β x) (t : Fin n → ℤ_[p]) (ht : ∑ b, t b = 0) :
    ∃ T : F →* Multiplicative ℤ_[p], Continuous T ∧ ∀ b, T (x b) = Multiplicative.ofAdd (t b) := by
  obtain ⟨T, hT, -, -, hx⟩ := SurfaceGroupDouble.dbl_markLim p α β x hM (Multiplicative ℤ_[p]) (ActionOnDouble.proP_multiplicative_padicInt p)
    (fun _ => 1) (fun _ => 1) (fun b => Multiplicative.ofAdd (t b)) (by
      simp only [rel, List.prod_ofFn, ← ofAdd_sum, ht]
      simp)
  exact ⟨T, hT, hx⟩

variable (b0 : Fin n) {N : ℕ} (y : Fin N → F) (J : Fin N → Finset (Fin n)) (u : Fin N → ℤ_[p]ˣ)

end
end
end AbsoluteGrothendieck.GenusZeroAndOpenSubgroups.LaminarFamilyFunctions
