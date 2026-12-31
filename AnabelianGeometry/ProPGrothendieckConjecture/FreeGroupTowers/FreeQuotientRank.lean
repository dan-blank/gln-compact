import AnabelianGeometry.ProPGrothendieckConjecture.FreeGroupTowers.Statements
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupTowers.TowerInAlgebraicClosure
import AnabelianGeometry.ProPGrothendieckConjecture.CurvesBelowTowers.MaximalProPQuotient
import AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPCurveGroup.Main
import AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocal.Converse.UnramifiedSurfaceGroups

noncomputable section
namespace ProPGrothendieck.FreeGroupTowers
open AbsoluteGrothendieck AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.SecondMomentDistributions Matrix
open AbsoluteGrothendieck.L0 (Qb)
@[ext] structure vectorMatrixGroup (R : Type) (r : ℕ) where
  v : Fin r → R
  m : Matrix (Fin r) (Fin r) R
section
variable {R : Type} [CommRing R] {r : ℕ}
instance vectorMatrixGroupMul : Mul (vectorMatrixGroup R r) := ⟨fun x y => ⟨x.v + y.v, x.m + y.m + vecMulVec x.v y.v⟩⟩
instance vectorMatrixGroupOne : One (vectorMatrixGroup R r) := ⟨⟨0, 0⟩⟩
instance vectorMatrixGroupInv : Inv (vectorMatrixGroup R r) := ⟨fun x => ⟨-x.v, vecMulVec x.v x.v - x.m⟩⟩
theorem vectorMatrixGroup_mul_v (x y : vectorMatrixGroup R r) : (x * y).v = x.v + y.v := rfl
theorem vectorMatrixGroup_mul_m (x y : vectorMatrixGroup R r) : (x * y).m = x.m + y.m + vecMulVec x.v y.v := rfl
theorem vectorMatrixGroup_one_v : (1 : vectorMatrixGroup R r).v = 0 := rfl
theorem vectorMatrixGroup_one_m : (1 : vectorMatrixGroup R r).m = 0 := rfl
theorem vectorMatrixGroup_inv_v (x : vectorMatrixGroup R r) : x⁻¹.v = -x.v := rfl
theorem vectorMatrixGroup_inv_m (x : vectorMatrixGroup R r) : x⁻¹.m = vecMulVec x.v x.v - x.m := rfl
instance vectorMatrixGroupGroup : Group (vectorMatrixGroup R r) := Group.ofLeftAxioms
  (fun x y z => by ext <;> simp [vectorMatrixGroup_mul_v, vectorMatrixGroup_mul_m, vecMulVec_apply] <;> ring)
  (fun x => by ext <;> simp [vectorMatrixGroup_mul_v, vectorMatrixGroup_mul_m, vectorMatrixGroup_one_v, vectorMatrixGroup_one_m])
  (fun x => by ext <;> simp [vectorMatrixGroup_mul_v, vectorMatrixGroup_mul_m, vectorMatrixGroup_one_v, vectorMatrixGroup_one_m, vectorMatrixGroup_inv_v, vectorMatrixGroup_inv_m, vecMulVec_apply])
end
end ProPGrothendieck.FreeGroupTowers
