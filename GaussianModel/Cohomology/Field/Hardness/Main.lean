import GaussianModel.MaassForms.HardSubspace.Permutations.SudakovFernique
import GaussianModel.Ramanujan.Pigeonhole.Width
import GaussianModel.Cohomology.Field.Hardness.EqualDimensions
import GaussianModel.Cohomology.Statement
import GaussianModel.Ramanujan.Field.ScalarExtension
noncomputable section
namespace GaussianCohomology.Fields
open Filter MeasureTheory GaussianFoundations GaussianFoundations.Laurent RamanujanBound Equiv
open Maass.HardSubspace₂.Permutations (gauss)
open scoped BigOperators
variable {N N' R σ : Type} [Ring N] [Norm N] [Ring N'] [Norm N'] [OpField R] [Fintype σ] [DecidableEq σ] {n : ℕ} {K K' : ℝ}

variable (N) in
def Hard : Prop := ∃ K > (0 : ℝ), ∃ᶠ n : ℕ in atTop, ∃ (r : ℕ) (ν : ℝ → N) (H : _) (s : Fin r → Fin n → Bool), Steady ν H (K ^ 2 / n) ∧
  √n / K ≤ 𝔼 ξ, width ν H (matchSum ξ s)

theorem Hard.map [Neumann N] [Neumann N'] (φ : N →+* N') : Hard N → Hard N' := fun ⟨K, p, h⟩ =>
  ⟨K, p, h.mono fun _ ⟨r, _, _, s, h, w⟩ => ⟨r, _, _, s, h.map φ, by simpa only [width_map]⟩⟩

variable (R) in
theorem nonempty_flatten (ι : Type) [Fintype ι] [DecidableEq ι] [Nonempty ι] : Nonempty (Matrix ι ι R →+* R) := by
  obtain ⟨E, e, o, -⟩ := exists_matrix_units R ι
  obtain ⟨m, d⟩ := RamanujanBound.exists_copies R ℕ Bool
  have c (x y) := (d Bool.false_ne_true x y).commute.symm.mul_mul_mul_comm
  refine ⟨.mk' ⟨⟨fun A => ∑ i, ∑ j, m false (A i j) * m true (E i j), by simp [Matrix.one_apply, ← map_sum, o]⟩, fun A B => ?_⟩
    (by simp [add_mul, Finset.sum_add_distrib])⟩
  simp only [Matrix.mul_apply, map_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_comm.trans (by simp only [Finset.mul_sum, c, ← map_mul (m true), e]; simp [apply_ite (m true)])

open Statement (RealField)
variable {F : Type} [RealField F]

theorem mul_le_left (x y : F) : ‖x * y‖ ≤ ‖x‖ := (le_min_iff.1 (RealField.mul_le x y)).1
theorem mul_le_right (x y : F) : ‖x * y‖ ≤ ‖y‖ := (le_min_iff.1 (RealField.mul_le x y)).2

local instance neumann : Neumann F := by
  refine ⟨RealField.norm_one, RealField.eq_zero, RealField.add_le, mul_le_left, mul_le_right, RealField.norm_add, RealField.regular,
    fun {x y} a b => ?_, RealField.complete⟩
  have pos {x : F} (h : x ≠ 0) : 0 < ‖x‖ := (le_trans (by simpa using RealField.add_le (0 : F) 0) (mul_le_left x 0)).lt_of_ne' (mt RealField.eq_zero h)
  obtain ⟨S, -, c, l⟩ := RealField.lies x
  obtain ⟨T, -, d, m⟩ := RealField.lies y
  obtain ⟨g, o⟩ : ∃ g : Statement.Sym, Disjoint S (g '' T) := Site.exists_disjoint d c
  have e := (RealField.tensor (y := g • y) ⟨S, le_rfl, c, l⟩ ⟨_, o.subset_compl_left, d.image g, fun h f => by
    simpa [mul_smul, inv_smul_eq_iff] using m (g⁻¹ * h * g) fun s n => by simp [f _ ⟨s, n, rfl⟩]⟩).2
  obtain ⟨_, -, ⟨θ, rfl⟩, -, h⟩ := RealField.swaps g ∅ {y} (by simp) (by simp) _ (mul_pos (pos a) (pos ((smul_ne_zero_iff_ne g).2 b)))
  refine ⟨θ, fun z => (h y (by simp)).not_ge (le_trans ?_ ((mul_le_left _ (-↑θ⁻¹)).trans (mul_le_right x _)))⟩
  simp [mul_sub, ← mul_assoc, z, e]

theorem steady_iff {r ν δ} {H : Perm (Fin r) → F} : Statement.Steady ν H δ ↔ Steady ν H δ :=
  ⟨fun h => ⟨⟨h.le, h.bounded⟩, h.parts, h.norm_le, h.question⟩, fun h => ⟨h.parts, h.le, h.bounded, h.norm_le, h.question⟩⟩

theorem hard_iff : Statement.Hard F ↔ Hard F := by unfold Statement.Hard Hard matchSum; simp only [steady_iff, Fintype.card_fin]; rfl

theorem _root_.GaussianCohomology.Statement.Hard.map {L : Type} [RealField L] (h : Statement.Hard F) (φ : F →+* L) : Statement.Hard L :=
  hard_iff.2 ((hard_iff.1 h).map φ)

end GaussianCohomology.Fields
