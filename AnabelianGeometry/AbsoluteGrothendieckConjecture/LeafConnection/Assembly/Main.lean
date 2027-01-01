import AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafConnection.Assembly.LevelAndRadii
import AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafConnection.AddingVariables.Main
import AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafConnection.DirectImage.ClassSeparation


namespace AbsoluteGrothendieck.LeafAlmostInvariantDescent.LeafConnectionAssembly
open AbsoluteGrothendieck.LeafAlmostInvariantDescent AbsoluteGrothendieck.T0 AbsoluteGrothendieck.L0 AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.KummerTheory AbsoluteGrothendieck.OpenSubgroupModule.GaussPointLeaf AbsoluteGrothendieck.OpenSubgroupModule.CoboundaryClassNorm AbsoluteGrothendieck.LeafAlmostInvariantDescent.LineCoordinates Filter Topology
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem exists_fractionEquiv_galois {g m : ℕ} {G : GaussField₂ p g} {H0 : Subgroup (AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal.padicInertiaSubgroup p)} (Y : Gal G H0) (w : Fin (m + 1) → ℤ)
    (σ : Y.Γ) : ∃ τ : LeafSeriesFractionField m G.CC ≃+* LeafSeriesFractionField m G.CC, ∀ f, τ (ik f) = ik (Y.act w σ f) := by
  refine exists_fractionEquiv_twist _ (fun x => ⟨σ⁻¹ • x, smul_inv_smul σ x⟩) _ fun i => zpow_ne_zero _ ?_
  exact (((Units.isUnit _).map (GaussFieldAbelConverse.zc p)).map G.io).ne_zero

variable (p)

end
end AbsoluteGrothendieck.LeafAlmostInvariantDescent.LeafConnectionAssembly
