import AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyThree.Part03
import AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part01.Part01.Part25

noncomputable section
namespace ProPGrothendieck.CurveTowers.W
open IntermediateField ProPGrothendieck.CurveTowers.F ProPGrothendieck.CurveTowers.G
open ProPGrothendieck.CurveTowers.A.P (Su DistinguishedElements Kv CentralizerFixesRootsOfUnity p0S p0_orb p0_fin mem_iff_mem_of_pow_sub_lt_one)
open ProPGrothendieck.CurveTowers.S (p0_int)
open AbsoluteGrothendieck.L0 (Qb)
open scoped Pointwise
variable {p : ℕ} [hp : Fact p.Prime] {Y : Su p} {T : BranchedGaloisCover (Qb p) Y.Q} {v : AbsoluteValue T.KK ℝ} {D : Derivation (Qb p) T.KK T.KK} {x : T.KK}
variable (T v D x) in
structure p0A : Prop where
  auxiliaryFullCondition : CentralizerFixesRootsOfUnity T
  na : IsNonarchimedean v
  vc : ∀ c : Qb p, v (algebraMap _ _ c) = ‖c‖
  xm : x ∈ fx (Qb p) T.af ⊤
  dx : D x = 1
  iso : ∀ d a, v (T.af d a) = v a
  oy : ∀ O : OpenSubgroup Y.Q, DistinguishedElements T v ⊆ O → Gd v D (fx (Qb p) T.af O) x
  rt : ∃ t : Y.Q →* Y.Q, IsRetractionOfRank Y.g t ∧ (t.ker : Set Y.Q) = DistinguishedElements T v
  st : ∀ W d, IsSpecialFibrePoint₂ p v W → Kv (T.af d) W → d ∈ DistinguishedElements T v
variable (T v D x) in
structure p0B (X : CurveTowers.S.CharPTower p) (A : Subring T.KK) (r : A →+* X.E) (ρ : Y.Q →* X.F) : Prop extends p0A T v D x where
  mem : ∀ a, a ∈ A ↔ v a ≤ 1 ∧ ∀ d ∈ DistinguishedElements T v, T.af d a = a
  ker : ∀ a, r a = 0 ↔ v a < 1
  c : Continuous ρ
  s : Function.Surjective ρ
  k : (ρ.ker : Set Y.Q) = DistinguishedElements T v
  eqv : ∀ d (a a' : A), a' = T.af d a → r a' = ρ d • r a
  con : ∀ b, (∃ c, b = algebraMap X.k _ c) ↔ ∃ (a : A) (c : Qb p), a.1 = algebraMap _ _ c ∧ r a = b
  rs : Function.Surjective r
  act : ∀ d, ∀ a ∈ A, T.af d a ∈ A
  der : ∀ a a' : A, D a = a' → X.d (r a) = r a'
  xx : ∀ a : A, a = x → r a = X.x
variable {X : CurveTowers.S.CharPTower p} {A : Subring T.KK} {r : A →+* X.E} {ρ : Y.Q →* X.F} (h : p0B T v D x X A r ρ)
include h
variable {W : ValuationSubring X.E} {W' : ValuationSubring T.KK} (P : IsSpecialFibrePoint₂ p v W') (e : ∀ a : A, a.1 ∈ W' ↔ r a ∈ W)
include P e
omit P e
end ProPGrothendieck.CurveTowers.W
