import AnabelianGeometry.AbsoluteGrothendieckConjecture.TowerBranchPoint.TowerEnlargement.Faithfulness
import AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataSplitting.GaussFamilies.ClosureAlgebraicallyClosed
import AnabelianGeometry.AbsoluteGrothendieckConjecture.TowerBranchPoint.Statement
import AnabelianGeometry.AbsoluteGrothendieckConjecture.TowerBranchPoint.ZerosNearCusps.LeadingForms

namespace AbsoluteGrothendieck.W82.En
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.L0 AbsoluteGrothendieck.CrossedProductTowers AbsoluteGrothendieck.CrossedProductTowers.E3 AbsoluteGrothendieck.TowerFormsPoints
  AbsoluteGrothendieck.TowerFormsPoints.KY Filter Topology
noncomputable section
variable {p : ℕ} [Fact p.Prime] {X : Ctx p} {A : Arith X}

def conjComapSubgroup (f : X.F) (W : Subgroup X.F) : Subgroup X.F := W.comap (MulAut.conj f).toMonoidHom

theorem mem_conjugateSubgroup_iff (f : X.F) (W : Subgroup X.F) (v : X.F) : v ∈ conjComapSubgroup f W ↔ f * v * f⁻¹ ∈ W := by
  rfl

theorem isOpen_conjugateSubgroup (f : X.F) {W : Subgroup X.F} (hW : IsOpen (W : Set X.F)) : IsOpen (conjComapSubgroup f W : Set X.F) := by
  have : (conjComapSubgroup f W : Set X.F) = (fun v => f * v * f⁻¹) ⁻¹' (W : Set X.F) := by
    ext v; exact mem_conjugateSubgroup_iff f W v
  rw [this]; exact hW.preimage (by fun_prop : Continuous fun v : X.F => f * v * f⁻¹)

end
end AbsoluteGrothendieck.W82.En
