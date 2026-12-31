import AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part01.Statements.Part06
import AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part02.Part07

noncomputable section
namespace ProPGrothendieck.CurveTowers.A.P
open Filter ProPGrothendieck.CurveTowers.F ProPGrothendieck.CurveTowers.G ProPGrothendieck.CurveTowers.O ProPGrothendieck.CurveTowers.C
open AbsoluteGrothendieck.L0 (Qb)
variable {p : ℕ} [hp : Fact p.Prime] {Y : ProPGrothendieck.CurveTowers.A.P.Su p} (T : BranchedGaloisCover (Qb p) Y.Q) (v : AbsoluteValue T.KK ℝ) (D : Derivation (Qb p) T.KK T.KK) (x : T.KK) (W : ValuationSubring T.KK) (s y : T.KK) (I : Subgroup Y.Q) (R : Subring T.KK)
structure c3S : Prop where
  vi : ∀ d a, v (T.af d a) = v a
  hI : ∀ {d}, d ∈ I ↔ d ∈ DistinguishedElements T v
  sep : ∀ d, (∀ O : OpenSubgroup Y.Q, I ≤ O → d ∈ O) → d ∈ I
  co : ProPGrothendieck.CurveTowers.A.P.IsUnbranchedDiscParameter T v x W s
  ds : v (D s) = 1
  hR : ∀ {a}, a ∈ R ↔ a ∈ OrdinaryDiscRegularFunctions T x W
  x0 : x ≠ 0
  xL : x ∈ fx (Qb p) T.af ⊤
  ey : y = x ∨ y = x⁻¹
  lv : ∀ O : OpenSubgroup Y.Q, I ≤ O → dsW v D (fx _ T.af O) y W ∧ ∀ a ∈ fx (Qb p) T.af O, v (D a) ≤ v a
  dR : ∀ a ∈ R, D a / D s ∈ R
  ex : ∀ S, ProPGrothendieck.CurveTowers.A.P.IsUnbranchedDiscParameter T v x W S → ∀ c : ℂ_[p], ‖c‖ < 1 → ∃ z, IsOrdinaryDiscPoint T x W z ∧ z S = c
  le : ∀ z, IsOrdinaryDiscPoint T x W z → ∀ a ∈ R, ‖z a‖ ≤ v a
  fr : ∀ (O : OpenSubgroup Y.Q) z, IsOrdinaryDiscPoint T x W z → ∀ d, (∀ a ∈ R, a ∈ fx (Qb p) T.af O → z (T.af d a) = z a) → d ∈ O
def c3U (S : T.KK) : Prop := S ∈ chartLocalRing (fx (Qb p) T.af ⊤) y W ∧ W.valuation S < 1 ∧ W.valuation (D S / D s) = 1
variable {T v D x W s y I R} {a S : T.KK} {z z' : T.KK → ℂ_[p]} {O : OpenSubgroup Y.Q}
end ProPGrothendieck.CurveTowers.A.P
