import GaussianModel.MaassForms.Line.Frames.StandardTower
import GaussianModel.MaassForms.Line.Interpolation.Defs
import GaussianModel.MaassForms.Curve.Frames

noncomputable section
set_option linter.unusedSectionVars false
namespace Maass.Line
open GaussianFoundations Adic Filter Topology Polynomial Matrix Module Fractions IsUltrametricDist
open scoped Kronecker
variable {ℓ : ℕ} [Fact ℓ.Prime] {σ : Scale} {E : Type} [NontriviallyNormedField E] [IsUltrametricDist E] [CharZero E] (F : Quadratic ℓ E)
  {k : Lin} [Tensor k] [Complete k] (𝒜 : Adic σ E k) {r : σ → ℤ} {w W : ℝ} {ι : σ → Type} [∀ i, Fintype (ι i)] {d : σ → ℕ}

def second (u : Plane ℓ) : Filter (Plane ℓ) := map₂ (fun v a => u + v + addr ℓ a) (𝓝 0) (⨅ r, 𝓟 (disc ℓ r : Set _))

namespace Fractions
variable {κ α β : σ → Type} [∀ i, Fintype (κ i)] {a : ∀ i, Matrix (α i) (ι i) E} {b : ∀ i, Matrix (β i) (κ i) E} {B C : ℝ}

def Shrinks (C : ℝ) (a : ∀ i, Matrix (α i) (ι i) E) (Y : ∀ i, Submodule E (ι i → E)) : Prop :=
  ∀ᶠ i in σ.𝒰, ∀ x ∈ Y i, ∀ u, ‖(a i *ᵥ x) u‖ ≤ Real.exp (C * σ.N i) * ‖x‖

theorem exists_depth [∀ i, Fintype (α i)] (a : ∀ i, Matrix (α i) (ι i) E) {ε : ℝ} (e : 0 < ε) : ∃ C, ∀ Z, Shrinks C a Z → dim Z ≤ share (Kills a) + ε := by
  classical
  obtain ⟨Y, p, b, proj, ⟨B, bd⟩, inv, l⟩ := exists_outer (a := a) (lt_add_of_pos_right _ e)
  refine ⟨-1 - B, fun Z h => le_trans (le_of_tendsto_of_tendsto (tendsto_dim Z) (tendsto_dim Y) ?_) l.le⟩
  filter_upwards [h, bd] with i h bd
  gcongr
  refine ((p i).mulVecLin.restrict fun x _ => (proj i).mem x : Z i →ₗ[E] Y i).finrank_le_finrank_of_injective
    ((injective_iff_map_eq_zero _).2 fun ⟨x, m⟩ z => Subtype.ext (norm_le_zero_iff.1 ?_))
  have z : p i *ᵥ x = 0 := congrArg Subtype.val z
  have := Adic.norm_mulVec_le (Real.exp_nonneg _) bd (a i *ᵥ x)
  grw [(pi_norm_le_iff_of_nonneg (by positivity)).2 (h x m), mulVec_mulVec, eq_sub_of_add_eq' (inv i), sub_mulVec, z, one_mulVec, sub_zero, ← mul_assoc,
    ← Real.exp_add, ← add_mul, add_sub_cancel] at this
  nlinarith [show Real.exp (-1 * σ.N i) < 1 by simpa using σ.N_pos i]

variable [∀ i, DecidableEq (ι i)] [∀ i, DecidableEq (κ i)] {Y : ∀ i, Submodule E (ι i → E)} {p : ∀ i, Matrix (ι i) (ι i) E}

theorem Shrinks.mul (h : Shrinks C a Y) (proj : ∀ i, IsProj (Y i) (p i)) : ∀ᶠ i in σ.𝒰, ∀ u v, ‖(a i * p i) u v‖ ≤ Real.exp (C * σ.N i) :=
  h.mono fun i h u v => (h ((p i).col v) (by simpa using (proj i).mem (Pi.single v 1)) u).trans
    (mul_le_of_le_one_right (Real.exp_nonneg _) ((pi_norm_le_iff_of_nonneg zero_le_one).2 fun _ => (proj i).norm_le ..))

end Fractions

end Maass.Line
