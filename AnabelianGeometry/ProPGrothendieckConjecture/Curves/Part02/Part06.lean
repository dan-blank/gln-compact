import AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part02.Part05
import AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part05.Part09
import AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part09.Part04
import AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part04.Part05

noncomputable section
namespace ProPGrothendieck.CurveTowers.C
open Filter ProPGrothendieck.SurfaceActionWeightCriterion ProPGrothendieck.CurveTowers.F ProPGrothendieck.CurveTowers.G ProPGrothendieck.CurveTowers.O
open AbsoluteGrothendieck.L0 (Qb)
variable {p : ℕ} [hp : Fact p.Prime] {Y : ClosedProPSurfaceGroup p} (T : BranchedGaloisCover (Qb p) Y.Q) (v : AbsoluteValue T.KK ℝ) (D : Derivation (Qb p) T.KK T.KK) (x : T.KK) (W : ValuationSubring T.KK) (s y : T.KK) (I : Subgroup Y.Q) (R : Subring T.KK)
structure c3S : Prop where
  vi : ∀ d a, v (T.af d a) = v a
  hI : ∀ {d}, d ∈ I ↔ d ∈ AuxiliaryGroupSubset T v
  sep : ∀ d, (∀ O : OpenSubgroup Y.Q, I ≤ O → d ∈ O) → d ∈ I
  co : O.DiscAuxiliaryCondition T v x W s
  ds : v (D s) = 1
  hR : ∀ {a}, a ∈ R ↔ a ∈ DiscRegularFunctions₂ T x W
  x0 : x ≠ 0
  xL : x ∈ fx (Qb p) T.af ⊤
  ey : y = x ∨ y = x⁻¹
  lv : ∀ O : OpenSubgroup Y.Q, I ≤ O → dsW v D (fx _ T.af O) y W ∧ ∀ a ∈ fx (Qb p) T.af O, v (D a) ≤ v a
  derivationQuotientMem : ∀ a ∈ R, D a / D s ∈ R
  ex : ∀ S, O.DiscAuxiliaryCondition T v x W S → ∀ c : ℂ_[p], ‖c‖ < 1 → ∃ z, IsDiscPoint₂ T x W z ∧ z S = c
  le : ∀ z, IsDiscPoint₂ T x W z → ∀ a ∈ R, ‖z a‖ ≤ v a
  fr : ∀ (O : OpenSubgroup Y.Q) z, IsDiscPoint₂ T x W z → ∀ d, (∀ a ∈ R, a ∈ fx (Qb p) T.af O → z (T.af d a) = z a) → d ∈ O
def c3U (S : T.KK) : Prop := S ∈ chartLocalRing (fx (Qb p) T.af ⊤) y W ∧ W.valuation S < 1 ∧ W.valuation (D S / D s) = 1
variable {T v D x W s y I R} {a S : T.KK} {z z' : T.KK → ℂ_[p]} {O : OpenSubgroup Y.Q}
end ProPGrothendieck.CurveTowers.C
