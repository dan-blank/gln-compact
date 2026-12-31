import AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasNineteen.Part03
import AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part05.Part03
import AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part05.Part15
import AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part05.Part11
import AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part05.Part09
import AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part05.Part19
import AnabelianGeometry.ProPGrothendieckConjecture.MarkedExtensions.FieldTheory.Part02

noncomputable section
namespace ProPGrothendieck.CurveTowers.S
open IntermediateField ProPGrothendieck.SurfaceActionWeightCriterion ProPGrothendieck.CurveTowers.F ProPGrothendieck.CurveTowers.G
open AbsoluteGrothendieck.L0 (Qb)
open scoped Pointwise
variable {p : ℕ} [hp : Fact p.Prime] {Y : ClosedProPSurfaceGroup p} {T : BranchedGaloisCover (Qb p) Y.Q} {v : AbsoluteValue T.KK ℝ} {D : Derivation (Qb p) T.KK T.KK} {x : T.KK}
  {X : CharPTower p} {A : Subring T.KK} {r : A →+* X.E} {ρ : Y.Q →* X.F} (h : p0B T v D x X A r ρ)
omit hp in
theorem finiteDimensional_adjoin_transcendental_of_genus {k M : Type} [Field k] [CharZero k] [IsAlgClosed k] [Field M] [Algebra k M] {n : ℕ} (g : IsFunctionFieldOfGenus k M n) {t : M} (ht : Transcendental k t) : FiniteDimensional k⟮t⟯ M := by
  obtain ⟨_, _, _, -⟩ := g
  have : Algebra.EssFiniteType k (RatFunc k) := fg_top_iff.1 (RatFunc.adjoin_X (K := k) ▸ fg_adjoin_of_finite (Set.finite_singleton _))
  have := IsLocalization.isAlgebraic (RatFunc k) (nonZeroDivisors (Polynomial k))
  refine MarkedExtensions₂.finiteDimensional_adjoin_of_trdeg_eq_one (fg_top_iff.2 (.comp k (RatFunc k) M)) ?_ ht
  have a := lift_trdeg_add_eq k (RatFunc k) M
  have b := trdeg_add_eq k (Polynomial k) (A := RatFunc k)
  rw [Polynomial.trdeg_of_isDomain, trdeg_eq_zero (R := Polynomial k), add_zero] at b
  rw [← b, trdeg_eq_zero (R := RatFunc k)] at a
  simpa using a.symm
include h
end ProPGrothendieck.CurveTowers.S
