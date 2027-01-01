import GaussianModel.FormsAsCovers.Boundary.UnitHalves.Basic
import GaussianModel.AllRanks.Chain.Structure
import GaussianModel.FormsAsCovers.FormsAtInfinity.Patch.StoppingTimeDivisor
import GaussianModel.FormsAsCovers.Boundary.TriangularPlaces.MassComparison
import GaussianModel.FormsAsCovers.SheafTests.Tubes.LatticeParameters
import GaussianModel.AllRanks.TestFunctions.Cutoff
import GaussianModel.FormsAsCovers.Boundary.GoodPrimes.BoundedLatticeDuration
import GaussianModel.AllRanks.EntryTimes.Divisors
import GaussianModel.FormsAsCovers.Boundary.Basic
import GaussianModel.FormsAsCovers.Boundary.WhittakerInduction.Defs
import GaussianModel.FormsAsCovers.Boundary.TriangularPlaces.AdelicInvariance
import GaussianModel.FormsAsCovers.FormsAtInfinity.Patch.Main
import GaussianModel.FormsAsCovers.Boundary.WhittakerInduction.RadonMeasures
import GaussianModel.FormsAsCovers.Boundary.FormalSheaves.Main

noncomputable section
namespace FormsAsCovers.Boundary.Tower
open Grand Grand.Limit FormsAsCovers.Graph FormsAsCovers.Tests Filter Topology
variable {n : ℕ} {P : Type} [Divisors P] {c : P → Chain n} {τ a b v : P → ℝ} {ι : Type*} {F : Filter ι} {T : ι → Sheaves P} {w : ℝ}

variable (c F) in
def IsCell (X : ∀ i, Cones (T i) τ) (a : P → ℝ) : Prop :=
  ∃ (b Z : P → ℝ) (m : ℕ), IsDivisor b ∧ Small c Z ∧ b ≤ m • a⁺ + Z ∧ ∀ᶠ i in F, (X i).Dies b 0

variable (F) in
def Cancels (X : ∀ i, Cones (T i) τ) (K : P → ℝ) : Prop := IsDivisor K ∧ ∀ᶠ i in F, ∀ D l, (T i).Eff D → (X i).Dies (D + K) l → (X i).Dies D l

variable {X : ∀ i, Cones (T i) τ} (rich : Tendsto T F (allPlaces P).rich)

include rich in
theorem IsCell.inf : IsCell c F X a → IsCell c F X b → IsCell c F X (a ⊓ b) := by
  intro ⟨u, Z, m, d, s, le, k⟩ ⟨u', Z', m', d', s', le', k'⟩
  have e : IsDivisor (u ⊓ u') := d.min d'
  refine ⟨_, _, 2 * (m + m'), isDivisor_nsmul e 2, (s.abs.add s'.abs).smul 2, fun p => ?_, ?_⟩
  · have x : u p ≤ m • max (a p) 0 + Z p := le p
    have y : u' p ≤ m' • max (b p) 0 + Z' p := le' p
    change 2 • min (u p) (u' p) ≤ (2 * (m + m')) • max (min (a p) (b p)) 0 + 2 * (|Z p| + |Z' p|)
    have z (k : ℕ) := nsmul_nonneg (le_max_right (min (a p) (b p)) 0) k
    rw [mul_smul, two_smul, two_smul, add_smul]
    obtain e | e := min_choice (a p) (b p) <;> rw [e] at z ⊢ <;>
      linarith [z m, z m', min_le_left (u p) (u' p), min_le_right (u p) (u' p), le_abs_self (Z p), le_abs_self (Z' p), abs_nonneg (Z p), abs_nonneg (Z' p)]
  filter_upwards [k, k', rich.eventually (eventually_div e)] with i using (X i).inf

abbrev support (pos : 0 ≤ τ) (on : ∃ a, IsCell c F X a) : Support P n :=
  ⟨c, τ, pos, {a | IsCell c F X a}, on, fun _ h _ k => ⟨_, IsCell.inf rich h k, inf_le_left, inf_le_right⟩⟩

variable (pos : 0 ≤ τ) (on : ∃ a, IsCell c F X a) (generic : ∀ {N}, N ≠ 0 → Cancels F X fun p => legs (c p) N)

end FormsAsCovers.Boundary.Tower
