import GaussianModel.FormsAsCovers.Boundary.NearlyFlatSheaves.DivisorEquations
import GaussianModel.FormsAsCovers.Boundary.FormalLimit.HorocycleFamily

noncomputable section
namespace FormsAsCovers.Boundary.Flat
open CategoryTheory RamanujanBound RamanujanBound.Axes RamanujanBound.Axes.Large Grand.GradedComplexes FormsAsCovers.Tests FormsAsCovers.Tests.Mods FormsAsCovers.Boundary.Tower Filter Topology
open Grand (Chain HasField)
open Grand.Limit (Divisors IsConvex)
open FormsAsCovers.Graph (IsDivisor)
variable {n : ℕ} {P : Type} {c : P → Chain n} {τ β κ u W : P → ℝ} {w : ℝ}

variable (c) in
def fibres (m : ℕ) : P → ℝ := fun p => legs (c p) m.factorial

theorem fibres_mono : Monotone (fibres c) := fun _ _ l _ => legs_mono _ (Nat.factorial_dvd_factorial l) (Nat.factorial_ne_zero _)

variable [Divisors P] [HasField n]

variable (c τ β κ) in
structure Places : Prop where
  units : HasUnits c
  fixed (p) : (c p).IsFixed
  dwells : Dwells c τ
  band : 0 ≤ τ ∧ IsConvex τ ∧ IsConvex (-τ)
  strict : IsDivisor β ∧ 0 ≤ β ∧ β ≤ τ
  edge : IsConvex κ ∧ 0 ≤ κ ∧ τ ≤ 2 • β + κ
  level : ∃ Z, Small c Z ∧ τ - β ≤ κ + Z
  legs (N) : N ≠ 0 → IsConvex (fun p => legs (c p) N) ∧ IsConvex (-fun p => legs (c p) N)

variable {t : AdelicVector n} {test : ∀ T : Sheaves P, (T.Ob → ℝ) → T.Ob → ℝ}

end FormsAsCovers.Boundary.Flat
