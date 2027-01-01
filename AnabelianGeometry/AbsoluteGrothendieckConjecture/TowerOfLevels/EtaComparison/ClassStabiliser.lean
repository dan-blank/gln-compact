import AnabelianGeometry.AbsoluteGrothendieckConjecture.TowerOfLevels.Lemmas
import AnabelianGeometry.AbsoluteGrothendieckConjecture.AbelRelationChowForm.DeterminantReduction.Main
import AnabelianGeometry.AbsoluteGrothendieckConjecture.TowerOfLevels.ChowForms.LinearFactors

namespace AbsoluteGrothendieck.LevelTower.Pp
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.L0
  AbsoluteGrothendieck.CrossedProductTowers Filter Topology Matrix
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem galois_apply_beta {X : Ctx p} {M : L0.Mod X} (z : Pt M) (σ : z.G.De) (a : M.B) : σ.1 (z.β a) = z.β a := by
  simp only [Pt.β, map_sum, map_mul, σ.2.2 _ (Yy.gaussField_theta_mem₂ _ _), σ.2.2 _ (Yy.io_mem_gaussField _ _)]

theorem eqv_beta_galois_map {X : Ctx p} {M : L0.Mod X} (z : Pt M) (σ : z.G.De) {x x' : z.G.CC} (h : Eqv z.β x x') :
    Eqv z.β (σ.1 x) (σ.1 x') := by
  obtain ⟨a, rfl⟩ := h
  exact ⟨a, by rw [map_add, galois_apply_beta]⟩

def ppS {X : Ctx p} {M : L0.Mod X} (z : Pt M) (x : z.G.CC) : Subgroup z.G.De where
  carrier := {σ | Eqv z.β x (σ.1 x)}
  one_mem' := ⟨0, by
    have h0 : z.β 0 = 0 := by simpa using top_beta_add z 0 0
    rw [h0, add_zero]; rfl⟩
  mul_mem' := fun {σ τ} h1 h2 => top_eqv_trans (top_beta_add z) h1 (eqv_beta_galois_map z σ h2)
  inv_mem' := fun {σ} h => by
    have h1 := eqv_beta_galois_map z σ⁻¹ h
    have e : (σ⁻¹).1 (σ.1 x) = x := σ.1.symm_apply_apply x
    rw [e] at h1
    exact top_eqv_symm (top_beta_add z) h1

end
end AbsoluteGrothendieck.LevelTower.Pp
