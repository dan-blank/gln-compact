import AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafConnection.LevelZeroModule.FractionField


namespace AbsoluteGrothendieck.LeafAlmostInvariantDescent.LevelZeroModule
open AbsoluteGrothendieck.LeafAlmostInvariantDescent AbsoluteGrothendieck.T0 AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.KummerTheory AbsoluteGrothendieck.OpenSubgroupModule.GaussPointLeaf AbsoluteGrothendieck.OpenSubgroupModule.CoboundaryClassNorm AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt Filter Topology AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.L0 Matrix
noncomputable section

variable {p : ℕ} [Fact p.Prime] {m : ℕ} (Z : LeafData₂ p m) (σ : Z.Y.Γ)

theorem m0_τK_φ (f : PS m Z.G.CC) : Z.τK σ (m0_φ Z 0 f) = m0_φ Z 0 (m0_τ Z σ f) := by
  rw [m0_φ_zero, m0_φ_zero, Z.fieldAction_embedding, m0_τ_apply]

end
end AbsoluteGrothendieck.LeafAlmostInvariantDescent.LevelZeroModule
