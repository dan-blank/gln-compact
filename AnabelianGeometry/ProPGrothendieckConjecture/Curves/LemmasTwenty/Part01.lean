import AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwenty.Part02
import AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwenty.Part03
import AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part01.Statements.Part05
import AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part01.Statements.Part01

noncomputable section
namespace ProPGrothendieck.CurveTowers.T.B
open Filter IntermediateField ProPGrothendieck.CurveTowers.F ProPGrothendieck.CurveTowers.G ProPGrothendieck.CurveTowers.R AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal Multiplicative
open ProPGrothendieck.CurveTowers.A.P (Su DistinguishedElements IsModelSubfield OrdinarySubgroupMapCondition cu Kv CentralizerFixesRootsOfUnity ClassesWithTwoPoles)
open ProPGrothendieck.CurveTowers.T.L (ResidueDisc₂ IsDiscParameter₂ LocalGaloisTower)
open ProPGrothendieck.CurveTowers.T.K (ClassKillsSubgroup Kx)
open AbsoluteGrothendieck.L0 (Qb)
section
variable {p : ℕ} [Fact p.Prime] {Y : Su p} (T : BranchedGaloisCover (Qb p) Y.Q) {r : ℕ} (S : CuspidalExtension.ProPSurfaceGroup p 1 (r + 1) Y.Q)
def CuspRelationOverLayer (U : Subgroup Y.Q) (y z : Fin (r + 1) × Y.Q) : Prop := y.1 = z.1 ∧ y.2 * z.2⁻¹ ∈ U
def CharacterLevelSubgroup₂ {U : Subgroup Y.Q} (τ : U →* Multiplicative ℤ_[p]) (k : ℕ) : Subgroup Y.Q := ((Ideal.span {(p : ℤ_[p]) ^ k}).toAddSubgroup.toSubgroup.comap τ).map U.subtype
structure Lw where
  U : OpenSubgroup Y.Q
  (τ s : U.toSubgroup →* Multiplicative ℤ_[p])
  (ν a k : ℕ)
  x : Fin (ν + 2) → U.toSubgroup
  G : Fin (ν + 1) → Fin (r + 1) × Y.Q
  𝓜 : Finset (Fin ν)
  cl : Continuous τ ∧ Continuous s ∧ τ (x 0) = ofAdd 1 ∧ τ (x 1) = 1 ∧ s (x 0) = 1 ∧ s (x 1) = ofAdd 1 ∧ ∀ i q, ∃ d : U.toSubgroup, d = cu S i q ∧ τ d = 1 ∧ s d = 1
  cs : (∀ m : Fin ν, x m.succ.succ = cu S (G m.succ).1 (G m.succ).2) ∧ (∀ y, ∃! m, CuspRelationOverLayer U.toSubgroup y (G m)) ∧ 𝓜.Nonempty ∧ a ≠ 0 ∧ k ≠ 0
variable {S} (l : Lw S)
def Lw.CuspPowerSubgroup (e a : ℕ) : Subgroup Y.Q := Kx l.x (Fin.cons 0 (Fin.cons e fun m => if m ∈ l.𝓜 then p ^ a else 1))
abbrev Lw.K := l.CuspPowerSubgroup 0 l.a
abbrev Lw.N := l.CuspPowerSubgroup (p ^ l.k) l.a
def Lw.GenusOneAuxiliaryNumber : ℕ := p ^ l.a + (p ^ l.a - 1) * l.𝓜.card
def Lw.Cv (𝓨 : Finset (Fin (r + 1) × Y.Q)) : Prop := ∀ y ∈ 𝓨, CuspRelationOverLayer l.U.toSubgroup y (l.G 0) ∨ ∃ m ∈ l.𝓜, CuspRelationOverLayer l.U.toSubgroup y (l.G m.succ)
def Lw.GenusOneLayerCondition (H : OpenSubgroup Y.Q) : Prop := l.N ≤ H ∧ (l.x 1).1 ∈ H ∧ H ≤ l.U
def IsClassKillingSubgroup (K H : Subgroup Y.Q) (E : Y.Q → ℤ_[p]) : Prop := K ≤ H ∧ OrdinarySubgroupMapCondition H E ∧ ∀ d ∈ K, E d = 0
structure FreeLayerGenusOne where
  O : OpenSubgroup Y.Q
  P : Type
  [p1 : Group P] [p2 : TopologicalSpace P] [p3 : IsTopologicalGroup P] [p4 : CompactSpace P] [p5 : TotallyDisconnectedSpace P]
  n : ℕ
  z : Fin (n + 2) → P
  q : O.toSubgroup →* P
  fe : A.IsFreeProPOn₂ p z ∧ Continuous q ∧ Function.Surjective q ∧ q.ker.map O.toSubgroup.subtype = l.K ∧ l.GenusOneLayerCondition O
  ge : ¬ commutator P ≤ (Subgroup.closure (q '' {d | ∃ i o t, d.1 = o * S.c i t * o⁻¹})).topologicalClosure
  rk : ∀ W : OpenSubgroup P, (∃ (k : ℕ) (y : Fin (k + 2) → W.toSubgroup), A.IsFreeProPOn₂ p y ∧ k ≠ 0 ∧ (k + 1) * p ^ l.a = l.GenusOneAuxiliaryNumber * (O.toSubgroup.relIndex l.U.toSubgroup * W.toSubgroup.index)) ∧
    ∀ (d : O.toSubgroup) (w : W.toSubgroup) i o t, d.1 = o * S.c i t * o⁻¹ → w = q d → w ≠ 1 → ∃ e : W.toSubgroup →* Multiplicative ℤ_[p], Continuous e ∧ e w ≠ 1
attribute [instance] FreeLayerGenusOne.p1 FreeLayerGenusOne.p2 FreeLayerGenusOne.p3 FreeLayerGenusOne.p4 FreeLayerGenusOne.p5
variable (N : Subfield T.KK) (v : AbsoluteValue T.KK ℝ) (D : Derivation (Qb p) T.KK T.KK) (ζ ϱ : ℕ → Qb p) (X : T.KK)
structure Lc (K I : Subgroup Y.Q) where
  Y' : L.Su p
  T' : LocalGaloisTower (Qb p) Y'.Q
  π : I →* Y'.Q
  ι : T'.KK →ₐ[Qb p] T.KK
  v' : AbsoluteValue T'.KK ℝ
  D' : Derivation (Qb p) T'.KK T'.KK
  Γ : Subgroup (RingAut T'.KK)
  ok : Continuous π ∧ Function.Surjective π ∧ ι.fieldRange = fx (Qb p) T.af K ∧ (∀ a, (∀ d, ι (T'.af (π d) a) = T.af d (ι a)) ∧ v' a = v (ι a) ∧ ι (D' a) = D (ι a)) ∧ ∀ γ, γ ∈ Γ ↔ ∃ σ ∈ InertialCentralizer T N ∅, ∀ a, ι (γ a) = σ (ι a)
end
end ProPGrothendieck.CurveTowers.T.B
