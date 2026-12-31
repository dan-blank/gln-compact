import AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwenty.Part04
import AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyOne.Part03

noncomputable section
namespace ProPGrothendieck.CurveTowers.U.W
open Filter IntermediateField ProPGrothendieck.CurveTowers.F ProPGrothendieck.CurveTowers.U.V ProPGrothendieck.CurveTowers.U.N Multiplicative Finset
open ProPGrothendieck.CurveTowers.A.P (Su IsModelSubfield)
open AbsoluteGrothendieck.L0 (Qb)
section
variable {p : ℕ} [Fact p.Prime] {Y : Su p} (T : BranchedGaloisCover (Qb p) Y.Q)
def mv (d : Y.Q) (V : ValuationSubring T.KK) : ValuationSubring T.KK := V.comap (T.af d).symm.toRingHom
def PlaceRelationOverLayer (U : Subgroup Y.Q) (V V' : ValuationSubring T.KK) : Prop := ∃ d ∈ U, mv T d V = V'
variable (t t' : Y.Q →* Multiplicative ℤ_[p])
def IsUnramifiedClassBasis : Prop := IsFunctionFieldOfGenus (Qb p) (fx (Qb p) T.af ⊤) 1 ∧ Continuous t ∧ Continuous t' ∧ Function.Surjective (t.prod t') ∧ t.ker ⊓ t'.ker = (Subgroup.closure {d | ∃ V, IsPlaceTrivialOnConstants (Qb p) V ∧ mv T d V = V}).topologicalClosure
def TowerLevelSubgroup (a k : ℕ) : Subgroup Y.Q := (Ideal.span {(p : ℤ_[p]) ^ a}).toAddSubgroup.toSubgroup.comap t ⊓ (Ideal.span {(p : ℤ_[p]) ^ k}).toAddSubgroup.toSubgroup.comap t'
structure El where
  D : Derivation (Qb p) T.KK T.KK
  O : ValuationSubring T.KK
  E : Fin 3 → ValuationSubring T.KK
  x : Subgroup Y.Q → T.KK
  (u w : Subgroup Y.Q → ValuationSubring T.KK → Qb p)
variable {T} (e : El T) (U : Subgroup Y.Q)
def El.y : T.KK := e.D (e.x U) / 2
def El.f : Cubic (Qb p) := ⟨1, -e.u U (e.E 1) - e.u U (e.E 2), e.u U (e.E 1) * e.u U (e.E 2), 0⟩
def El.EllipticSubgroupCondition (K : Subgroup Y.Q) : Prop := IsPlaceTrivialOnConstants (Qb p) e.O ∧ (∀ d a, e.D (T.af d a) = T.af d (e.D a)) ∧ ∀ U : OpenSubgroup Y.Q, K ≤ U → adjoin (Qb p) {e.x U, e.y U} = fx (Qb p) T.af U ∧ LiesOnCubicCurve ((e.f U).map (algebraMap _ _)) (e.x U) (e.y U) ∧
  e.x U ∉ e.O ∧ e.u U (e.E 0) = 0 ∧ (∀ i, IsPlaceTrivialOnConstants (Qb p) (e.E i) ∧ ¬ PlaceRelationOverLayer T U e.O (e.E i)) ∧ ∀ V, IsPlaceTrivialOnConstants (Qb p) V → ¬ PlaceRelationOverLayer T U e.O V → V.valuation (e.x U - algebraMap _ _ (e.u U V)) < 1 ∧ V.valuation (e.y U - algebraMap _ _ (e.w U V)) < 1
end
end ProPGrothendieck.CurveTowers.U.W
