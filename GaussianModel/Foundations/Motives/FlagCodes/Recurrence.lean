import GaussianModel.Foundations.Motives.FlagCodes.Corrections
import GaussianModel.Foundations.Motives.FlagCodes.CodeOrbits
import GaussianModel.Foundations.Motives.FlagGeometry.ReducedStacks
import GaussianModel.Foundations.Motives.FlagGeometry.StackLimits

noncomputable section
namespace GaussianFoundations.Motives.Arms
open Filter Topology MeasureTheory Set GaussianFoundations.Flag Real Galois
open Integers (PrimePlace placesOver window most most_iff Acts)
variable {L : Lin} [World L] {S : Set Site} {A C : ℕ → ℝ × ℝ → L.SubspaceFlag} {K : Ladder L S} {ε : ℝ}

variable (S A) in
structure Family : Prop where
  on (a i) : (A a i).In (On S ·)
  height_le (a κ ξ) : (A a (κ, ξ)).height ≤ .ofReal (exp ξ)
  position (a κ) : UniformContinuous fun ξ => Sq.mk (A a (κ, ξ))
  push (a ξ) : Continuous fun κ => Sq.mk (A a (κ, ξ))

variable (Q : IndependentSpectators L S (ℕ × ℚ))

variable [Sheaves L] [Places L] {D : PrimeDivisors L Nat.Primes}

variable (D) in
def HasPositiveWindowDensity (P : PrimePlace L → Prop) : Prop := ∀ ι > 0, ∃ c > 0, ∀ᶠ t in atTop, c ≤ window D ι t {ω | P ω}

theorem HasPositiveWindowDensity.mp {P P' : PrimePlace L → Prop} (h : HasPositiveWindowDensity D P) (k : ∀ᶠ ω in most D, P ω → P' ω) : HasPositiveWindowDensity D P' := fun ι i => by
  obtain ⟨c, p, h⟩ := h ι i
  refine ⟨c / 2, ENNReal.half_pos p.ne', ?_⟩
  filter_upwards [h, (most_iff.2 k ι).eventually_lt_const (ENNReal.half_pos p.ne')] with t h k
  contrapose! h
  exact ((measure_mono fun ω => by grind).trans (measure_union_le ..)).trans_lt ((ENNReal.add_lt_add h k).trans_eq c.add_halves)

theorem most_liesOver : ∀ᶠ ω in most D, LiesOver D ω.1 ω.2 := Integers.most_le_likely (Integers.likely_of_ae (.of_forall (ae_liesOver D)))

variable [Averages L]

end GaussianFoundations.Motives.Arms
