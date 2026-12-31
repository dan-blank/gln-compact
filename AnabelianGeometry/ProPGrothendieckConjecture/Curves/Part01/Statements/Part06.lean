import AnabelianGeometry.ProPGrothendieckConjecture.Curves.Statements.Part02

noncomputable section
namespace ProPGrothendieck.CurveTowers.A.P
open Filter IntermediateField ProPGrothendieck.CurveTowers.F ProPGrothendieck.CurveTowers.G ProPGrothendieck.CurveTowers.R AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal Multiplicative
open ProPGrothendieck.CurveTowers.M (HasConjugateTails)
open ProPGrothendieck.CurveTowers.C (LocalFieldPairCondition)
open AbsoluteGrothendieck.L0 (Qb)
structure Su (p : ℕ) [Fact p.Prime] where
  Q : Type
  [q1 : Group Q] [q2 : TopologicalSpace Q] [q3 : IsTopologicalGroup Q] [q4 : CompactSpace Q] [q5 : T2Space Q] [q6 : TotallyDisconnectedSpace Q]
  g : ℕ
  nn : Subgroup Q → ℕ
  odd : p ≠ 2
  pro : ∀ U : OpenSubgroup Q, ∃ e, U.toSubgroup.index = p ^ e
  sf : (∀ O, 2 ≤ nn O) ∧ Subgroup.center Q = ⊥ ∧ ∃ s : Finset Q, Dense (Subgroup.closure (s : Set Q) : Set Q)
attribute [instance] Su.q1 Su.q2 Su.q3 Su.q4 Su.q5 Su.q6
section
variable {p : ℕ} [Fact p.Prime] {Y : Su p} (T : BranchedGaloisCover (Qb p) Y.Q) (v : AbsoluteValue T.KK ℝ) (D : Derivation (Qb p) T.KK T.KK)
def CentralizerFixesRootsOfUnity : Prop := ∀ σ : RingAut T.KK, (∀ q, Commute σ (T.af q)) → ∀ (c : T.KK) k, c ^ p ^ k = 1 → σ c = c
def DistinguishedElements : Set Y.Q := {d | ∀ a, v a ≤ 1 → v (T.af d a - a) < 1}
def IsModelSubfield (N : Subfield T.KK) : Prop := (∃ B : Finset T.KK, N = Subfield.closure (B ∪ Set.range fun c : ℚ_[p] => algebraMap (Qb p) _ (algebraMap _ _ c))) ∧ adjoin (Qb p) (N : Set T.KK) = fx _ T.af ⊤ ∧ Normal N T.KK
end
def ForAllCoversWithDerivation (R : ∀ (p : ℕ) [Fact p.Prime] (Y : Su p) (T : BranchedGaloisCover (Qb p) Y.Q), AbsoluteValue T.KK ℝ → Derivation (Qb p) T.KK T.KK → T.KK → Prop) : Prop := ∀ (p : ℕ) [Fact p.Prime] (Y : Su p) (T : BranchedGaloisCover (Qb p) Y.Q) (v : AbsoluteValue T.KK ℝ) D x,
  CentralizerFixesRootsOfUnity T → IsNonarchimedean v → (∀ c : Qb p, v (algebraMap _ _ c) = ‖c‖) → x ∈ fx (Qb p) T.af ⊤ → D x = 1 → R p Y T v D x
open Polynomial
section
variable {p : ℕ} [Fact p.Prime] {Y : Su p} (T : BranchedGaloisCover (Qb p) Y.Q) (v : AbsoluteValue T.KK ℝ) (D : Derivation (Qb p) T.KK T.KK) (x : T.KK) (ζ : ℕ → Qb p) (τ : Y.Q →* Multiplicative ℤ_[p]) (W : ValuationSubring T.KK)
def OrdinarySubgroupMapCondition (H : Subgroup Y.Q) (E : Y.Q → ℤ_[p]) : Prop := ContinuousOn E H ∧ ∀ a ∈ H, ∀ b ∈ H, E (a * b) = E a + E b
end
def EveryClassIsNormBelow {p : ℕ} [Fact p.Prime] {Y : Su p} (P : OpenSubgroup Y.Q) : Prop := ∀ V ≤ P, ∀ (W : Subgroup V.toSubgroup) [W.FiniteIndex] (e : V.toSubgroup →* Multiplicative ℤ_[p]), IsOpen (W : Set V.toSubgroup) → Continuous e →
  ∃ l : W →* Multiplicative ℤ_[p], Continuous l ∧ MonoidHom.transfer l = e
end ProPGrothendieck.CurveTowers.A.P
