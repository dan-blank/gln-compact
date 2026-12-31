import AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalDataConverse.NodalInstances.LineCoefficientAction

namespace AbsoluteGrothendieck.NodalDataConverse.In
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ClassGroupPTorsion AbsoluteGrothendieck.MarkedGraphOfGroups
open AbsoluteGrothendieck.L0 (Qb)
noncomputable section

abbrev in_sh {k n : ℕ} (r : ℕ) (vx : GraphFlag k n → Fin (r + 1)) : NodalGraphShape k n where
  r := r
  vx := vx
  gv _ := 0
  nv v := Fintype.card {b : GraphFlag k n // vx b = v}
  ev _ := (Fintype.equivFin _).symm

def in_v1 : GraphFlag 1 1 → Fin (0 + 1) := fun _ => 0
def in_v2 : GraphFlag 1 4 → Fin (1 + 1)
  | Sum.inl (_, s) => if s then 1 else 0
  | Sum.inr j => if j.1 < 2 then 0 else 1

theorem oneVertex_nodalShape_valid : (in_sh 0 in_v1).IsStableConnectedWithLeg := by
  refine ⟨le_rfl, ?_, fun A h0 _ v => ?_⟩
  · change ∀ v : Fin (0 + 1), 3 ≤ 2 * 0 + Fintype.card {b : GraphFlag 1 1 // in_v1 b = v}
    decide
  · rw [Fin.fin_one_eq_zero v]
    exact h0

theorem twoVertex_nodalShape_valid : (in_sh 1 in_v2).IsStableConnectedWithLeg := by
  refine ⟨by decide, ?_, fun A h0 h => ?_⟩
  · change ∀ v : Fin (1 + 1), 3 ≤ 2 * 0 + Fintype.card {b : GraphFlag 1 4 // in_v2 b = v}
    decide
  · exact Fin.forall_fin_two.2 ⟨h0, (h 0).1 h0⟩

variable (p : ℕ) [Fact p.Prime]

end
end AbsoluteGrothendieck.NodalDataConverse.In
