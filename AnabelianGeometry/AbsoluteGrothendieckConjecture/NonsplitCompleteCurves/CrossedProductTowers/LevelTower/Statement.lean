import AnabelianGeometry.AbsoluteGrothendieckConjecture.NonsplitCompleteCurves.CrossedProductTowers.Notation.Part02
import AnabelianGeometry.AbsoluteGrothendieckConjecture.NonsplitCompleteCurves.CrossedProductTowers.LevelTower.Defs

section

namespace AbsoluteGrothendieck.SurfaceGroupCrossedProduct.CompleteCurveLocalTheorem.LevelTower
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.SurfaceGroupCrossedProduct.CompleteCurveLocalTheorem.L0
  AbsoluteGrothendieck.SurfaceGroupCrossedProduct.CompleteCurveLocalTheorem.CrossedProductTowers Filter Topology Matrix
noncomputable section
variable (p : ℕ) [Fact p.Prime]

variable {p}
variable (p)

def LevelMatricesCocycle : Prop := ∀ (X : Ctx p) (A : Arith X.toBase) (S : Sc A) (l : ℕ),
    (∀ e ∈ S.E0, ∀ e' ∈ S.E0, S.N l (e * e') = S.N l e * (S.N l e').map fun c => gl e • c) ∧
    (∀ v ∈ S.V l, S.N l (ClosedSurfaceTowers.CrossedProductTowers.CrossedProduct.inl v) = 1) ∧
    (∀ e ∈ S.E0, (∀ i j, S.N (l + 1) e ((S.s l).ι i) ((S.s l).ι j) = S.N l e i j) ∧
      (∀ i j, ∃ a : Qb p, S.N l e i j = algebraMap (Qb p) ℂ_[p] a) ∧
      (∀ y b, S.nv l e y (S.ι0 l b) = y (S.ι0 l b)) ∧
      ∀ y j, S.nv (l + 1) e y ((S.s l).ι j) = S.nv l e (fun j' => y ((S.s l).ι j')) j) ∧
    (∃ U : Subgroup (padicAbsGaloisGroup p), IsOpen (U : Set (padicAbsGaloisGroup p)) ∧ U ≤ S.U0 ∧
      ∀ e : CrossedProduct A, e.left ∈ S.V l → gl e ∈ U → e ∈ S.E0 ∧ S.N l e = 1) ∧
    (∀ v, ClosedSurfaceTowers.CrossedProductTowers.CrossedProduct.inl v ∈ S.E0 ↔ v ∈ S.V 0) ∧ S.V (l + 1) ≤ S.V l ∧ S.V l ≤ S.V 0 ∧
    IsOpen (S.V l : Set X.F) ∧ (∀ v ∈ S.V 0, ∀ w ∈ S.V l, v * w * v⁻¹ ∈ S.V l) ∧
    (∀ v ∈ S.V 0, ∀ v' ∈ S.V 0, ∀ y, S.nF l (v * v') y = S.nF l v (S.nF l v' y)) ∧ (∀ y, S.nF l 1 y = y) ∧
    (S.V (l + 1)).relIndex (S.V l) = p ^ (S.k l * (S.M l).h) ∧
    (S.M l).R - 1 = (S.V l).relIndex (S.V 0) * ((S.M 0).R - 1) ∧ l ≤ (S.V l).relIndex (S.V 0) ∧
    p ^ (∑ i ∈ Finset.range l, S.k i) ≤ (S.V l).relIndex (S.V 0) ∧
    Function.Injective (S.ι0 l) ∧ (∀ c, ‖S.φ0 l c‖ = ‖c‖) ∧ (∀ c, S.φ0 l ((S.z 0).G.io c) = (S.z l).G.io c) ∧
    ∀ j, S.φ0 l ((S.z 0).G.θ j) = (S.z l).G.θ (S.ι0 l j)

end
end AbsoluteGrothendieck.SurfaceGroupCrossedProduct.CompleteCurveLocalTheorem.LevelTower
end
