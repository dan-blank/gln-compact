import AnabelianGeometry.ProPGrothendieckConjecture.Curves.Statements.Part11
import AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part04.Main
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.GaloisKernel.Main
import AnabelianGeometry.ProPGrothendieckConjecture.CuspidalExtensions.PuncturedLine.FillingCusp

noncomputable section
namespace ProPGrothendieck.CurveTowers.S
open IntermediateField ProPGrothendieck.SurfaceActionWeightCriterion ProPGrothendieck.CurveTowers.F ProPGrothendieck.CurveTowers.G
open AbsoluteGrothendieck.L0 (Qb)
open scoped Pointwise
variable {p : ℕ} [hp : Fact p.Prime] {Y : ClosedProPSurfaceGroup p} {T : BranchedGaloisCover (Qb p) Y.Q} {v : AbsoluteValue T.KK ℝ} {D : Derivation (Qb p) T.KK T.KK} {x : T.KK}
variable (T v D x) in
structure p0A : Prop where
  auxiliaryFullCondition : T.IsFreeOnPlacesWithGenus Y.g
  na : IsNonarchimedean v
  vc : ∀ c : Qb p, v (algebraMap _ _ c) = ‖c‖
  xm : x ∈ fx (Qb p) T.af ⊤
  dx : D x = 1
  iso : ∀ d a, v (T.af d a) = v a
  oy : ∀ O : OpenSubgroup Y.Q, AuxiliaryGroupSubset T v ⊆ O → IsTowerFrame T v D x O
variable (T v D x) in
structure p0B (X : CharPTower p) (A : Subring T.KK) (r : A →+* X.E) (ρ : Y.Q →* X.F) : Prop extends p0A T v D x where
  mem : ∀ a, a ∈ A ↔ v a ≤ 1 ∧ ∀ d ∈ AuxiliaryGroupSubset T v, T.af d a = a
  ker : ∀ a, r a = 0 ↔ v a < 1
  c : Continuous ρ
  s : Function.Surjective ρ
  k : (ρ.ker : Set Y.Q) = AuxiliaryGroupSubset T v
  eqv : ∀ d (a a' : A), a' = T.af d a → r a' = ρ d • r a
  con : ∀ b, (∃ c, b = algebraMap X.k _ c) ↔ ∃ (a : A) (c : Qb p), a.1 = algebraMap _ _ c ∧ r a = b
  rs : Function.Surjective r
  act : ∀ d, ∀ a ∈ A, T.af d a ∈ A
  der : ∀ a a' : A, D a = a' → X.d (r a) = r a'
  xx : ∀ a : A, a = x → r a = X.x

variable (T) in
def p0S (a : T.KK) : OpenSubgroup Y.Q := ⟨(MulAction.stabilizer _ a).comap T.af, T.lin.2 a⟩

end ProPGrothendieck.CurveTowers.S
