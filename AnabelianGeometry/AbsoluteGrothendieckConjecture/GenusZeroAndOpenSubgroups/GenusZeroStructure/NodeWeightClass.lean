import AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusZeroAndOpenSubgroups.GenusZeroStructure.HomomorphismLift

namespace AbsoluteGrothendieck.GenusZeroAndOpenSubgroups.GenusZeroStructure
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules AbsoluteGrothendieck.ScaledProcyclicMoments AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.SenOperatorClosedSurface AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights
open AbsoluteGrothendieck.ProcyclicUniformWeights.OrthogonalProcyclicFiniteness₂ AbsoluteGrothendieck.SecondMomentDistributions.MM AbsoluteGrothendieck.ProcyclicUniformWeights.UniformWeights₂
noncomputable section
variable (p : ℕ) [Fact p.Prime]

section
variable {H0 : Subgroup (padicInertiaSubgroup p)} {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F]
  [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F] {ρ : H0 →* MulAut F}
  {n : ℕ} {α β : Fin 0 → F} {x : Fin n → F}

theorem z0_e_lin {l : F → ℤ_[p]} (hl : IsHom p ⊤ l) (e : Multiplicative ℤ_[p] →* F)
    (he : Continuous e) (a : ℤ_[p]) :
    l (e (Multiplicative.ofAdd a)) = a * l (e (Multiplicative.ofAdd 1)) := by
  have h : (fun a : ℤ_[p] => l (e (Multiplicative.ofAdd a))) =
      fun a => a * l (e (Multiplicative.ofAdd 1)) :=
    DenseRange.equalizer PadicInt.denseRange_natCast
      ((z0_cont p hl).comp (he.comp continuous_ofAdd)) (continuous_id.mul continuous_const)
      (funext fun k => by
        simp only [Function.comp]
        have : Multiplicative.ofAdd (k : ℤ_[p]) = (Multiplicative.ofAdd (1 : ℤ_[p])) ^ k := by
          rw [← ofAdd_nsmul, nsmul_one]
        rw [this, map_pow, isHom_map_pow₂ p hl trivial])
  exact congrFun h a

end
end
end AbsoluteGrothendieck.GenusZeroAndOpenSubgroups.GenusZeroStructure
