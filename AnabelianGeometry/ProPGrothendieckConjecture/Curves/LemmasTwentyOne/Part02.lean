import AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwenty.Part01
import AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyOne.Part06

noncomputable section
namespace ProPGrothendieck.CurveTowers.U.M
open Filter IntermediateField ProPGrothendieck.CurveTowers.F ProPGrothendieck.CurveTowers.U.V ProPGrothendieck.CurveTowers.U.N ProPGrothendieck.CurveTowers.U.W Multiplicative Finset
open ProPGrothendieck.CurveTowers.A.P (Su IsModelSubfield cu)
open ProPGrothendieck.CurveTowers.T.B (Lw)
open AbsoluteGrothendieck.L0 (Qb)
section
variable {p : ℕ} [Fact p.Prime] {Y : Su p} {T : BranchedGaloisCover (Qb p) Y.Q} (t t' : Y.Q →* Multiplicative ℤ_[p]) (e : El T)
variable (T) in
def HasRootsUnramifiedOffOrbits (U U' : Subgroup Y.Q) (R : Set (ValuationSubring T.KK)) (y : T.KK) : Prop := y ≠ 0 ∧ y ^ p ∈ fx (Qb p) T.af U ∧ ∀ V, IsPlaceTrivialOnConstants (Qb p) V → IsUnramifiedAtPlace T y V ∨ ∃ W ∈ R, PlaceRelationOverLayer T U' W V
variable (α : ℕ → Qb p) {Ω : Type} [Field Ω] [Algebra (Qb p) Ω] {v : AbsoluteValue Ω ℝ} (L : LimitField₂ p v) (ι : ℕ → T.KK →ₐ[Qb p] Ω)
def IsTowerLimit (f : ℕ → T.KK) (k : L.K) : Prop := L.HasLimitInField (fun a => ι a (f a)) k
def xs (k a : ℕ) : T.KK := (α a ^ 2)⁻¹ • e.x (TowerLevelSubgroup t t' a k)
def ys (k a : ℕ) : T.KK := (α a ^ 3)⁻¹ • e.y (TowerLevelSubgroup t t' a k)
def IsGenericPointOfLimitCurve (k : ℕ) : Prop := (∃ X, IsTowerLimit L ι (xs t t' e α k) X ∧ ∀ a, ¬ L.Lc a X) ∧ ∀ᶠ a in L.F, ∃ s, IsSmoothWithCoordinate (v.comp (ι a).injective) e.D (fx _ T.af (TowerLevelSubgroup t t' a k)) s
def FamilyLimitCondition (f : ℕ → T.KK) (b : L.K) : Prop := (∃ a, L.Lc a b) ∧ ∀ ι, IsGenericPointOfLimitCurve t t' e α L ι 0 → IsTowerLimit L ι f b
end
section
variable {p : ℕ} [Fact p.Prime] {Y : Su p} (T : BranchedGaloisCover (Qb p) Y.Q) {r : ℕ} (S : CuspidalExtension.ProPSurfaceGroup p 1 (r + 1) Y.Q) (V : Fin (r + 1) → ValuationSubring T.KK)
def EllipticCuspCondition : Prop := (∀ i, IsPlaceTrivialOnConstants (Qb p) (V i) ∧ ∀ d, mv T d (V i) = V i ↔ d ∈ Set.range (S.c i)) ∧ ∀ W d, IsPlaceTrivialOnConstants (Qb p) W → d ≠ 1 → mv T d W = W → ∃ i q, mv T q (V i) = W
variable {S}
def IsMarkedLevelLayer (l : Lw S) (t t' : Y.Q →* Multiplicative ℤ_[p]) (a : ℕ) (R : Set (ValuationSubring T.KK)) : Prop := l.U.toSubgroup = TowerLevelSubgroup t t' a 0 ∧ (∀ d, (t d.1).toAdd = p ^ a * (l.τ d).toAdd ∧ t' d.1 = l.s d) ∧ l.G 0 = (0, 1) ∧
  R = insert (V 0) {W | ∃ m ∈ l.𝓜, W = mv T (l.G m.succ).2 (V (l.G m.succ).1)}
end
end ProPGrothendieck.CurveTowers.U.M
