import ArtinConjecture.SolubleLayers.PadicPeriods.StationaryPhase.Operators

open Filter Topology
open scoped Matrix
set_option linter.unusedSectionVars false

namespace ArtinSoluble.P.Phase.LT
noncomputable section
variable {p : ℕ} [hp : Fact p.Prime] {T : Type} [NormedField T] [CharP T p] [PerfectRing T p] [IsUltrametricDist T]
  {f : ℕ} {κ : Type} [Field κ] [Fintype κ] [CharP κ p] {L : LT p T f κ} {d : Type} [Fintype d] [DecidableEq d]
  {R : Type} [NormedCommRing R] [NormOneClass R] [IsUltrametricDist R] {τ : Teich p T R}
  {F G : (d → L.X) → R} {ρ : d → T} {g : Matrix d d (WittVector p κ)} {b : d → WittVector p κ}
  {t : Idx p d → R} {U U' : Set (d → L.X)}

open Classical in
def _root_.ArtinSoluble.P.Phase.lev (a : IntAwayPrime p) : ℕ := Nat.find (a.2 : ∃ (n : ℕ) (m : ℤ), (a : ℚ) * p ^ n = m)

open Classical in
theorem lev_le {a : IntAwayPrime p} {n : ℕ} : lev a ≤ n ↔ ∃ m : ℤ, (a : ℚ) * p ^ n = m := by
  refine ⟨fun h => ?_, fun h => Nat.find_le h⟩
  obtain ⟨m, hm⟩ : ∃ m : ℤ, (a : ℚ) * p ^ lev a = m := Nat.find_spec (a.2 : ∃ (n : ℕ) (m : ℤ), (a : ℚ) * p ^ n = m)
  obtain ⟨k, rfl⟩ := Nat.le.dest h
  exact ⟨m * p ^ k, by push_cast; rw [← hm]; ring⟩

theorem lev_le' {a : IntAwayPrime p} {n : ℕ} : lev a ≤ n ↔ ∃ m : ℤ, (a : ℚ) = m * p ^ (-n : ℤ) := by
  simp [lev_le, eq_mul_inv_iff_mul_eq₀ (pow_ne_zero n (pQ (p := p)))]

variable [CompleteSpace R]

end
end ArtinSoluble.P.Phase.LT
