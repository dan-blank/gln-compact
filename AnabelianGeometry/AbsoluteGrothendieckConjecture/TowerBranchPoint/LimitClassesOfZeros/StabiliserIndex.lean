import AnabelianGeometry.AbsoluteGrothendieckConjecture.TowerBranchPoint.LimitClassesOfZeros.AutomorphismPairs
import ForMathlib.Compatibility.MemLp

namespace AbsoluteGrothendieck.W82.Ls
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.L0 AbsoluteGrothendieck.CrossedProductTowers AbsoluteGrothendieck.TowerFormsPoints AbsoluteGrothendieck.TowerFormsPoints.KY Filter Topology
noncomputable section
variable {p : ℕ} [Fact p.Prime]

def latticeScalingPower (p : ℕ) [Fact p.Prime] {n : ℕ} (N : Fin n → ℕ) (l : Fin n) : Qb p := (p : Qb p) ^ N l

theorem latticeScalingPower_ne_zero {n : ℕ} (N : Fin n → ℕ) (l : Fin n) : (latticeScalingPower p N l : Qb p) ≠ 0 :=
  pow_ne_zero _ (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)

theorem smul_algebraMap_latticeScalingPower (σ : padicAbsGaloisGroup p) {n : ℕ} (N : Fin n → ℕ) (l : Fin n) :
    σ • algebraMap (Qb p) ℂ_[p] (latticeScalingPower p N l) = algebraMap (Qb p) ℂ_[p] (latticeScalingPower p N l) := by
  change MulSemiringAction.toRingHom (padicAbsGaloisGroup p) ℂ_[p] σ _ = _
  unfold latticeScalingPower
  rw [map_pow, map_natCast, map_pow, map_natCast]

variable {X : Ctx p} {A : Arith X}

end
end AbsoluteGrothendieck.W82.Ls
