import AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.TowerOfLevels.Definitions.Notation
import AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.TowerOfLevels.Definitions.TowerStatements

section
namespace AbsoluteGrothendieck.CompleteCurveLocalTheorem.W72.Eta
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights
  AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.CompleteCurveLocalTheorem.L0 Filter Topology
noncomputable section
variable {p : ℕ} [Fact p.Prime]

section
variable {X : Ctx p} {M : Mod X} (z : Pt M)
theorem et_add (a b : M.B) : z.β (a + b) = z.β a + z.β b := by
  simp [Pt.β, et_form_add, mul_add, Finset.sum_add_distrib]
theorem et_sub (a b : M.B) : z.β (a - b) = z.β a - z.β b := by
  simp [Pt.β, et_form_sub, mul_sub, Finset.sum_sub_distrib]
theorem et_zero : z.β 0 = 0 := by simpa using et_sub z 0 0
theorem et_neg (a : M.B) : z.β (-a) = -z.β a := by simpa [et_zero] using et_sub z 0 a
theorem et_β_fix (σ : z.G.De) (a : M.B) : σ.1 (z.β a) = z.β a :=
  σ.2.2 _ (Subfield.sum_mem _ fun j _ => Subfield.mul_mem _ (et_θ_mem z.G j) (gaussField_constant_mem_subfield z.G _))
theorem et_refl (x : z.G.CC) : Eqv z.β x x := ⟨0, by simp [et_zero]⟩
theorem et_symm {x y : z.G.CC} (h : Eqv z.β x y) : Eqv z.β y x := by
  obtain ⟨a, rfl⟩ := h
  exact ⟨-a, by simp [et_neg]⟩
theorem et_trans {x y w : z.G.CC} (h : Eqv z.β x y) (h' : Eqv z.β y w) : Eqv z.β x w := by
  obtain ⟨a, rfl⟩ := h
  obtain ⟨b, rfl⟩ := h'
  exact ⟨a + b, by rw [et_add, add_assoc]⟩
theorem et_map (σ : z.G.De) {x y : z.G.CC} (h : Eqv z.β x y) : Eqv z.β (σ.1 x) (σ.1 y) := by
  obtain ⟨a, rfl⟩ := h
  exact ⟨a, by rw [map_add, et_β_fix]⟩
def et_St (x : z.G.CC) : Subgroup z.G.De where
  carrier := {σ | Eqv z.β x (σ.1 x)}
  one_mem' := et_refl z x
  mul_mem' := fun {σ τ} hσ hτ => et_trans z hσ (et_map z σ hτ)
  inv_mem' := fun {σ} hσ => by
    have h := et_symm z (et_map z σ⁻¹ hσ)
    have e : (σ⁻¹ : z.G.De).1 (σ.1 x) = x := σ.1.symm_apply_apply x
    rwa [e] at h
end
end
end AbsoluteGrothendieck.CompleteCurveLocalTheorem.W72.Eta
end
