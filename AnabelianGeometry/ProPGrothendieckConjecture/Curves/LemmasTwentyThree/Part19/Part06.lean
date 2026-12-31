import AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyThree.Part13.Part38

noncomputable section
namespace ProPGrothendieck.CurveTowers.W
open Filter IntermediateField ProPGrothendieck.CurveTowers.F ProPGrothendieck.CurveTowers.G Multiplicative ProPGrothendieck.CurveTowers.T Topology
open ProPGrothendieck.CurveTowers.A.P (Su DistinguishedElements)
open ProPGrothendieck.CurveTowers.T.K (ClassKillsSubgroup EveryKillingClassIsNorm)
open AbsoluteGrothendieck.L0 (Qb)
variable {p : ℕ} [hp : Fact p.Prime] {F : Type} [Field F] [Algebra (Qb p) F] {v : AbsoluteValue F ℝ} {D : Derivation (Qb p) F F} (na : IsNonarchimedean v) (cv : ∀ c : Qb p, v (algebraMap _ F c) = ‖c‖)
  {L L' : IntermediateField (Qb p) F} {s ω a b g : F} {ρ : ℝ} (sm : IsSmoothWithCoordinate v D L s)
include cv
theorem abv_prime_eq_inv_pos_lt_one : v p = (p : ℝ)⁻¹ ∧ 0 < v p ∧ v p < 1 := by
  rw [s0_nat cv, Padic.norm_p]; exact ⟨rfl, inv_pos.2 (Nat.cast_pos.2 hp.out.pos), inv_lt_one_of_one_lt₀ (Nat.one_lt_cast.2 hp.out.one_lt)⟩
include na
include sm
variable (mω : ω ∈ L) (vω : v ω = v (D s))
include mω vω
end ProPGrothendieck.CurveTowers.W
