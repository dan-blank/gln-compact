import AnabelianGeometry.AbsoluteGrothendieckConjecture.TowerBranchPoint.TowerEnlargement.ConjugateCuspidalPlace
import AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TowerBranchPoint.Defs


namespace AbsoluteGrothendieck.W82.En
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.L0 AbsoluteGrothendieck.CrossedProductTowers AbsoluteGrothendieck.CrossedProductTowers.E3 AbsoluteGrothendieck.TowerFormsPoints
  AbsoluteGrothendieck.TowerFormsPoints.KY Filter Topology

noncomputable section
variable {p : ℕ} [Fact p.Prime] {X : CtxAtEveryPrime p} {A : ArithAtEveryPrime X}

def conjComapSubgroupAtEveryPrime (f : X.F) (W : Subgroup X.F) : Subgroup X.F := W.comap (MulAut.conj f).toMonoidHom

theorem mem_conjugateSubgroup_iff_atEveryPrime (f : X.F) (W : Subgroup X.F) (v : X.F) : v ∈ conjComapSubgroupAtEveryPrime f W ↔ f * v * f⁻¹ ∈ W := by
  rfl

theorem isOpen_conjugateSubgroup_atEveryPrime (f : X.F) {W : Subgroup X.F} (hW : IsOpen (W : Set X.F)) : IsOpen (conjComapSubgroupAtEveryPrime f W : Set X.F) := by
  have : (conjComapSubgroupAtEveryPrime f W : Set X.F) = (fun v => f * v * f⁻¹) ⁻¹' (W : Set X.F) := by
    ext v; exact mem_conjugateSubgroup_iff_atEveryPrime f W v
  rw [this]; exact hW.preimage (by fun_prop : Continuous fun v : X.F => f * v * f⁻¹)

end

end AbsoluteGrothendieck.W82.En
