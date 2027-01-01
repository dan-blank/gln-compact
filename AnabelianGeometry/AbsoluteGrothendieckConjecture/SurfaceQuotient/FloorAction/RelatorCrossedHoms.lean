import AnabelianGeometry.AbsoluteGrothendieckConjecture.SurfaceQuotient.FloorAction.SurfaceRelator

namespace AbsoluteGrothendieck.SurfaceGroupFreeCover
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.DeterminantFactorization MvPowerSeries
open scoped MvPowerSeries.WithPiTopology
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem ac_cont_S {T : Type} [TopologicalSpace T] {h : ℕ} (f : T → padicIntMvPowerSeries p h)
    (hf : ∀ I, Continuous fun t => coeff I (f t)) : Continuous f :=
  continuous_pi fun I => hf I

section
variable {H0 : Subgroup (padicInertiaSubgroup p)} {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F]
  [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F] {ρ : H0 →* MulAut F} {W : Subgroup F}



theorem ac_th_cont {T : Type} [TopologicalSpace T] {h : ℕ} (z : T → Fin h → ℤ_[p]) (hz : Continuous z) :
    Continuous fun t => th p (z t) := by
  apply ac_cont_S
  intro I
  have key := ((substitutionJointContinuity_holds p T Set.univ 1 h).1 (fun t => fun _ : Fin 1 => z t) (fun _ => grp p ![1])
    (fun a b => ((continuous_apply b).comp hz).continuousOn) (fun _ => continuousOn_const) I)
  rw [← continuousOn_univ]
  refine key.congr fun t _ => ?_
  show coeff I (th p (z t)) = coeff I (push p (fun _ : Fin 1 => z t) (grp p ![1]))
  have e := ((groupRingSubstitutionRules_holds p).2 1 h (fun _ : Fin 1 => z t)).2.1 ![1]
  have e2 : Matrix.vecMul ![(1 : ℤ_[p])] (fun _ : Fin 1 => z t) = z t := by
    funext j
    simp [Matrix.vecMul, dotProduct]
  rw [e2] at e
  exact congrArg (coeff I) e.symm

end

end
end AbsoluteGrothendieck.SurfaceGroupFreeCover
