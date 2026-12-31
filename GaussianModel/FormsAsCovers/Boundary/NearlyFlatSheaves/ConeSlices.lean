import GaussianModel.FormsAsCovers.Bounds.BandSheaves.KernelsAndImages

noncomputable section
namespace FormsAsCovers.Boundary.Flat
open CategoryTheory Limits Real RamanujanBound MeasureTheory
open Stability (arch)
variable {D : Type*} [Category D] [Preadditive D] [HasZeroObject D] [HasShift D ℤ] [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]
  {σ : Stability D} {cn : D → D} {A B C N X : D} {θ κ : ℝ}

variable (σ cn) in
structure IsCone : Prop where
  ext {A B C : D} : IsExt A B C → IsExt (cn A) (cn B) (cn C)
  below {θ : ℝ} {X : D} : σ.below θ X → σ.below θ (cn X)
  above {θ : ℝ} {X : D} : σ.above θ X → σ.above (θ - π) (cn X)
  proj (θ : ℝ) (X : D) : σ.proj θ (cn X) = 0

theorem abs_cos_eq {x : ℝ} (h : |x| ≤ π) : |cos x| = 2 * arch x - cos x := by
  obtain l | l := le_total |x| (π / 2)
  · rw [Stability.arch_of_le l, abs_of_nonneg (cos_nonneg_of_mem_Icc (abs_le.1 l))]; ring
  · rw [Stability.arch_of_ge l, abs_of_nonpos (cos_abs x ▸ cos_nonpos_of_pi_div_two_le_of_le l (by linarith [pi_pos]))]; ring

variable [IsTriangulated D]

theorem IsCone.mass_le (h : IsCone σ cn) (p : 0 ≤ κ) (l : κ ≤ π / 2) (a : σ.above θ N) (t : σ.Cuts (θ + κ) N B C) :
    σ.mass (cn N) * sin κ ≤ 2 * (σ.rk (θ - π / 2) (cn B) + σ.rk (θ + κ - π / 2) (cn B)) := by
  have rk (φ) (m : φ ≤ θ + κ - π / 2) : ∫ x, (2 * arch (x - φ) - cos (x - φ)) ∂σ.meas (cn N) ≤ 2 * σ.rk φ (cn B) := by
    rw [integral_sub (σ.integrable (by fun_prop) _) (σ.integrable (by fun_prop) _), ← σ.proj_eq_integral, h.proj, integral_const_mul, sub_zero]
    simpa [σ.rk_of_above (θ := φ - π) (h.above t.above)] using! σ.rk_le₁ (h.ext t.1) φ
  grw [mul_add, ← rk _ le_rfl, ← rk _ (by linarith), ← integral_add (σ.integrable (by fun_prop) _) (σ.integrable (by fun_prop) _)]
  refine σ.mass_mul_le_integral (σ.integrable (by fun_prop) _) ((σ.ae_of_between ⟨h.above a, h.below t.below⟩).mono fun x ⟨_, _⟩ => ?_)
  rw [← abs_cos_eq (abs_le.2 ⟨by linarith, by linarith⟩), ← abs_cos_eq (abs_le.2 ⟨by linarith, by linarith⟩)]
  nth_rw 1 [show κ = x - (θ - π / 2) - (x - (θ + κ - π / 2)) by ring, sin_sub]
  refine (le_abs_self _).trans ((abs_sub ..).trans ?_)
  grw [abs_mul, abs_mul, abs_sin_le_one, abs_sin_le_one]; linarith

end FormsAsCovers.Boundary.Flat
