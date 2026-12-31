import ArtinConjecture.SolubleLayers.PadicPeriods.Residues.Logarithm
noncomputable section
open Filter Topology
open scoped Matrix
namespace ArtinSoluble.P.LubinTateResidues
open Phase Phase.LT
set_option linter.unusedSectionVars false
variable {p : ℕ} [hp : Fact p.Prime] {C : Type} [NormedField C] [NormedAlgebra (PadicAlgCl p) C] [IsUltrametricDist C]
  [CompleteSpace C] {B : Boundary p C} {f : ℕ} {κ : Type} [Field κ] [Fintype κ] [CharP κ p] {L : Cover B f κ} {n : ℕ}
  {d : Type} [Fintype d] [DecidableEq d]
local notation "𝕠" => WittVector p κ

variable {S : Set d} {U : Set (d → L.X)} {F G : (d → L.X) → C} {h : ℕ} {r r' : ℝ} {ρ : d → B.T}

variable (L) in
def Ann (h : ℕ) (r : ℝ) : Prop := ∃ s, 1 < s ∧ s < (p : ℝ) ^ f ∧ r = ϖ L ^ (s * ((p : ℝ) ^ f) ^ h)

theorem one_lt_prime_pow_div_prime (L : Cover B f κ) : 1 < (p : ℝ) ^ f / p := (one_lt_div pR0).2 (lt_self_pow₀ pR L.two_le)

theorem ann_rad (h) : Ann L h ‖L.rad h‖ := ⟨_, one_lt_prime_pow_div_prime L, div_lt_self (pow_pos pR0 _) pR, ϖ_rad h⟩

theorem Ann.pos (a : Ann L h r) : 0 < r := by obtain ⟨s, -, -, rfl⟩ := a; exact ϖ_rpow_pos _

theorem Ann.lt (a : Ann L h r) : r < 1 := by
  obtain ⟨s, k, -, rfl⟩ := a
  have := pR0 (p := p)
  exact Real.rpow_lt_one ϖ_pos.le ϖ_lt (by positivity)

theorem Ann.cen (a : Ann L h r) {b : 𝕠} (hb : (p : 𝕠) ^ h ∣ b) : ‖b • L.ξ‖ < r := by
  obtain ⟨s, -, k, rfl⟩ := a
  have := pR0 (p := p)
  refine (L.norm_dvd hb _).trans_lt ?_
  rw [← L.norm_ppow, ϖ_ξ', ϖ_lt_iff]; gcongr

theorem rad_of_ann (a : ∀ i, Ann L h ‖ρ i‖) : Rad ρ := ⟨fun i => norm_pos_iff.1 (a i).pos, fun i => (a i).lt⟩

end ArtinSoluble.P.LubinTateResidues
