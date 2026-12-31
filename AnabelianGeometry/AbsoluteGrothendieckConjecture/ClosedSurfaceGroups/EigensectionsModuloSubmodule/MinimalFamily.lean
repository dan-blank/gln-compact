import AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.EigensectionsModuloSubmodule.SolutionIsEigensectionKey

namespace AbsoluteGrothendieck.CompleteCurveLocalTheorem.EigensectionsModSubmodule
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.GaussFields.LogDerivativeLimits AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights
  AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.FreeProPHodgeTateWeights.B AbsoluteGrothendieck.SenOperatorDepthTwo.E AbsoluteGrothendieck.L0 Filter Topology AbsoluteGrothendieck.TransportRankOne
  AbsoluteGrothendieck.TransportRankOne.S0 AbsoluteGrothendieck.TransportRankOne.EigensectionSubspace
noncomputable section
variable {p : ℕ} [Fact p.Prime] {CC : Type} [NontriviallyNormedField CC] [CharZero CC] {h R m q : ℕ}
  {β : (Fin h → ℤ_[p]) → CC} {T : Matrix (Fin R) (Fin R) (PowerSeries CC)} {xs : Fin R → CC}
  {ws : Fin R → Fin R → PowerSeries CC}
  {E : Matrix (Fin R) (Fin m) (PowerSeries CC)} {W : Matrix (Fin R) (Fin q) (PowerSeries CC)}
  {La : Matrix (Fin m) (Fin R) (PowerSeries CC)} {La' : Matrix (Fin q) (Fin R) (PowerSeries CC)}
  {g : PowerSeries CC} {Γ : Matrix (Fin m) (Fin m) (PowerSeries CC)}
local notation "s" => (PowerSeries.X : PowerSeries CC)
local notation "∂" => PowerSeries.derivative (R := CC)

theorem eq_zero_of_W_mulVec_eq_zero (hI : Inv2 E W La La' g) (k : Fin q → PowerSeries CC) (hk : W.mulVec k = 0) : k = 0 := by
  have := congrArg La'.mulVec hk
  rw [Matrix.mulVec_mulVec, hI.2.2.2.2, Matrix.smul_mulVec, Matrix.one_mulVec, Matrix.mulVec_zero] at this
  exact (smul_eq_zero.1 this).resolve_left hI.1

theorem leftInverses_mulVec_add_eq_smul (hI : Inv2 E W La La' g) (f : Fin m → PowerSeries CC) (k : Fin q → PowerSeries CC) :
    La.mulVec (E.mulVec f + W.mulVec k) = g • f ∧ La'.mulVec (E.mulVec f + W.mulVec k) = g • k := by
  simp only [Matrix.mulVec_add, Matrix.mulVec_mulVec, hI.2.1, hI.2.2.1, hI.2.2.2.1, hI.2.2.2.2, Matrix.smul_mulVec,
    Matrix.one_mulVec, Matrix.zero_mulVec, add_zero, zero_add, and_self]

theorem sc_sat (hI : Inv2 E W La La' g) {g' : PowerSeries CC} (hg' : g' ≠ 0) {v : Fin R → PowerSeries CC}
    {f : Fin m → PowerSeries CC} {k : Fin q → PowerSeries CC} (hv : g' • v = E.mulVec f + W.mulVec k) :
    g • v = E.mulVec (La.mulVec v) + W.mulVec (La'.mulVec v) := by
  have h1 : g' • La.mulVec v = g • f := by rw [← Matrix.mulVec_smul, hv, (leftInverses_mulVec_add_eq_smul hI f k).1]
  have h2 : g' • La'.mulVec v = g • k := by rw [← Matrix.mulVec_smul, hv, (leftInverses_mulVec_add_eq_smul hI f k).2]
  apply smul_right_injective _ hg'
  show g' • g • v = g' • (E.mulVec (La.mulVec v) + W.mulVec (La'.mulVec v))
  rw [smul_add, ← Matrix.mulVec_smul E, ← Matrix.mulVec_smul W, h1, h2, smul_comm, hv, smul_add, Matrix.mulVec_smul,
    Matrix.mulVec_smul]

theorem sc_Th_E (hS : IsEigensectionConnection p β T E W La La' g Γ) (f : Fin m → PowerSeries CC) (k : Fin q → PowerSeries CC) :
    ∃ k', g • ThetaConnection T (E.mulVec f + W.mulVec k) =
      E.mulVec ((g * s) • (fun j => ∂ (f j)) + s • Γ.mulVec f) + W.mulVec k' := by
  obtain ⟨-, -, -, -, -, -, hW, hE⟩ := hS
  choose a ha using hW
  refine ⟨∑ j, f j • La'.mulVec (ThetaConnection T fun r => E r j) +
    g • fun i => s * ∂ (k i) + (1 + PowerSeries.C (a i) * s) * k i, ?_⟩
  rw [sc_Th_add, smul_add, Matrix.mulVec_add W, ← add_assoc, Matrix.mulVec_smul W, sc_mv W k, sc_comb ha, ← sc_mv]
  congr 1
  rw [sc_mv E f, Th_finset_sum, Finset.smul_sum, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul,
    Matrix.mulVec_mulVec, Matrix.mulVec_sum, sc_mv E, sc_mv (E * Γ), Finset.smul_sum, Finset.smul_sum,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Th_smul_leibniz, smul_add, smul_comm g (f j), hE j, Matrix.mulVec_smul]
  funext r
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

end
end AbsoluteGrothendieck.CompleteCurveLocalTheorem.EigensectionsModSubmodule
