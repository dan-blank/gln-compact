import AnabelianGeometry.AbsoluteGrothendieckConjecture.TowerBranchPoint.ZerosNearCusps.LeadingForms

namespace AbsoluteGrothendieck.W82.G3
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.L0 AbsoluteGrothendieck.CrossedProductTowers AbsoluteGrothendieck.TowerFormsPoints Filter Topology AbsoluteGrothendieck.TowerFormsPoints.KY
noncomputable section
variable {p : ℕ} [Fact p.Prime]

variable {X : Ctx p} {A : Arith X} {M M1 M' : Mod X} {z : Pt M} {z1 : Pt M1} {z' : Pt M'}
  {j : M1.B →ₗ[ℤ_[p]] M.B} {ι : Fin (M.d + 1) ≃ Fin (M1.d + 1)} {φ : z.G.CC ≃+* z1.G.CC}

theorem sub_form_apply_eq (hs : Sub z z1 j ι φ) (i : Fin (M.d + 1)) (v : X.F) (hv : v ∈ M1.V) : fm z1 (ι i) v = fm z i v := by
  simp only [fm]
  rw [hs.2.2.1, ← hs.2.1 v hv]

theorem sub_map_lin (hs : Sub z z1 j ι φ) (a : Fin (M.d + 1) → ℂ_[p]) : φ (lin z a) = lin z1 (a ∘ ι.symm) := by
  rw [lin, lin, map_sum, ← ι.sum_comp]
  exact Finset.sum_congr rfl fun i _ => by simp [hs.2.2.2.2.1, hs.2.2.2.2.2]

theorem sub_beta_eq_map (hs : Sub z z1 j ι φ) (a : M1.B) : z1.β a = φ (z.β (j a)) := by
  rw [show z.β (j a) = lin z fun i => form (z.c i) (j a) from rfl, sub_map_lin hs]
  exact Finset.sum_congr rfl fun i _ => by simp [← hs.2.2.1]

end
end AbsoluteGrothendieck.W82.G3
