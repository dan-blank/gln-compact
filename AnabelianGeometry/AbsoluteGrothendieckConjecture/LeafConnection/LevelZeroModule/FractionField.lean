import AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafConnection.LevelZeroModule.Defs


namespace AbsoluteGrothendieck.LeafAlmostInvariantDescent.LevelZeroModule
open AbsoluteGrothendieck.LeafAlmostInvariantDescent AbsoluteGrothendieck.T0 AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.KummerTheory AbsoluteGrothendieck.OpenSubgroupModule.GaussPointLeaf AbsoluteGrothendieck.OpenSubgroupModule.CoboundaryClassNorm AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt Filter Topology AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.L0 Matrix
noncomputable section

variable {p : ℕ} [Fact p.Prime] {m : ℕ} (Z : LeafData₂ p m) (a : Fin m → ℕ∞)

def m0_φ : PS m Z.G.CC →+* LeafSeriesFractionField m Z.G.CC := ik.comp (specializeRingHom a)
theorem m0_φ_apply (f : PS m Z.G.CC) : m0_φ Z a f = ik (sp a f) := congrArg ik (specializeRingHom_apply a f)
theorem m0_φ_zero (f : PS m Z.G.CC) : m0_φ Z 0 f = ik f := by rw [m0_φ_apply, specialize_zero]
def fractionFieldRelationData : vectorRelationData (LeafSeriesFractionField m Z.G.CC) Z.M.R Z.M.f := (m0_X Z).map (m0_φ Z a)

theorem m0_φq_ne : m0_φ Z a Z.q ≠ 0 := by rw [m0_φ_apply]; exact toFraction_ne_zero (m0_q_ne Z a)
def projectionAlongVector (y : Fin Z.M.R → LeafSeriesFractionField m Z.G.CC) : Fin Z.M.R → LeafSeriesFractionField m Z.G.CC := (fractionFieldRelationData Z a).D⁻¹ • ((fractionFieldRelationData Z a).P *ᵥ y)

end
end AbsoluteGrothendieck.LeafAlmostInvariantDescent.LevelZeroModule
