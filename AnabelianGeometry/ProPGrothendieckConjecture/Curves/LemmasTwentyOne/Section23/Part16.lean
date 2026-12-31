import AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyOne.Part06
import AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasNineteen.Part07
import AnabelianGeometry.ProPGrothendieckConjecture.FunctionFieldTowers.TowerGaloisTheory

noncomputable section
namespace ProPGrothendieck.CurveTowers.U
open IntermediateField ProPGrothendieck.CurveTowers.S ProPGrothendieck.SurfaceActionLimitTower.A ProPGrothendieck.CurveTowers.U.W
open ProPGrothendieck.CurveTowers.A.P (Su)
open AbsoluteGrothendieck.L0 (Qb)
variable {p : ℕ} [Fact p.Prime] {Y : Su p} {T : BranchedGaloisCover (Qb p) Y.Q} {V V' : ValuationSubring T.KK} {d d' : Y.Q} {a b : T.KK}
theorem mem_translate_iff : a ∈ mv T d V ↔ T.af d⁻¹ a ∈ V := by rw [map_inv]; rfl
theorem translate_mul_eq_translate_translate : mv T (d * d') V = mv T d (mv T d' V) := SetLike.ext fun _ => by simp only [mem_translate_iff, mul_inv_rev, map_mul]; rfl
variable {e : El T} {K : Subgroup Y.Q} (ok : e.EllipticSubgroupCondition K) {U : OpenSubgroup Y.Q} (le : K ≤ U)
include ok
include le
end ProPGrothendieck.CurveTowers.U
