import AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part02.Part05
import AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part05.Part09
import AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part09.Part04
import AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part04.Part05

noncomputable section
namespace ProPGrothendieck.CurveTowers.C
open Filter ProPGrothendieck.SurfaceActionWeightCriterion ProPGrothendieck.CurveTowers.F ProPGrothendieck.CurveTowers.G ProPGrothendieck.CurveTowers.O
open AbsoluteGrothendieck.L0 (Qb)
theorem c3_per {M : Type} [AddCommGroup M] {f : ℕ → M} {q : ℕ} (h : ∀ j, f (q + j) = f j) (n : ℕ) : ∑ j ∈ Finset.range q, f (j + n) = ∑ j ∈ Finset.range q, f j := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have := (Finset.sum_range_succ' (fun j => f (j + n)) q).symm.trans (Finset.sum_range_succ _ q)
    rw [h, zero_add, add_left_inj, ih] at this
    exact .trans (Finset.sum_congr rfl fun j _ => by rw [add_right_comm, add_assoc]) this
variable {p : ℕ} [hp : Fact p.Prime] {Y : ClosedProPSurfaceGroup p} {T : BranchedGaloisCover (Qb p) Y.Q} {v : AbsoluteValue T.KK ℝ} {D : Derivation (Qb p) T.KK T.KK} {x : T.KK} {W : ValuationSubring T.KK} {s y : T.KK} {I : Subgroup Y.Q} {R : Subring T.KK}
  {a u : T.KK} {k : ℕ} {ξ : Qb p} {T₀ : Y.Q} (z : IsPrimitiveRoot ξ (p ^ k)) (hu : ∀ d, ∃ n : ℕ, T.af d u = ξ ^ n • u) (t0 : T₀ ∈ I) (t1 : T.af T₀ u = ξ • u)
include z hu t0 t1
end ProPGrothendieck.CurveTowers.C
