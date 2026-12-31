import AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwenty.Part01
import AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyOne.Part06

noncomputable section
namespace ProPGrothendieck.CurveTowers.U.M
open Filter IntermediateField ProPGrothendieck.CurveTowers.F ProPGrothendieck.CurveTowers.U.V ProPGrothendieck.CurveTowers.U.N ProPGrothendieck.CurveTowers.U.W Multiplicative Finset
open ProPGrothendieck.CurveTowers.A.P (Su IsModelSubfield cu)
open ProPGrothendieck.CurveTowers.T.B (Lw)
open AbsoluteGrothendieck.L0 (Qb)
section
variable {p : ℕ} [Fact p.Prime] {Y : Su p} (T : BranchedGaloisCover (Qb p) Y.Q) {r : ℕ} (S : CuspidalExtension.ProPSurfaceGroup p 1 (r + 1) Y.Q) (V : Fin (r + 1) → ValuationSubring T.KK)
variable {S}
def IsMarkedLevelLayer (l : Lw S) (t t' : Y.Q →* Multiplicative ℤ_[p]) (a : ℕ) (R : Set (ValuationSubring T.KK)) : Prop := l.U.toSubgroup = TowerLevelSubgroup t t' a 0 ∧ (∀ d, (t d.1).toAdd = p ^ a * (l.τ d).toAdd ∧ t' d.1 = l.s d) ∧ l.G 0 = (0, 1) ∧
  R = insert (V 0) {W | ∃ m ∈ l.𝓜, W = mv T (l.G m.succ).2 (V (l.G m.succ).1)}
end
end ProPGrothendieck.CurveTowers.U.M
