import GaussianModel.Foundations.Laurent.Clifford.Defs
import GaussianModel.Foundations.Laurent.Clifford.StateEstimates

namespace GaussianFoundations.Laurent.Clifford
open Mean
open scoped Matrix.Norms.L2Operator
universe u
variable {G : Type u} [Group G] [TopologicalSpace G] (j : Irrep G → ℂ)

abbrev Mat (ρ : Irrep G) := Matrix (Fin ρ.dim) (Fin ρ.dim) ℂ

noncomputable def minus (ρ : Irrep G) (a : ℝ) (g : G) : Mat ρ := tilt (-j ρ) a (star (ρ.hom g - 1))

noncomputable def plus (ρ : Irrep G) (a : ℝ) (g : G) : Mat ρ := tilt (1 + j ρ) a (ρ.hom g - 1)

@[simp] theorem minus_zero (ρ) : minus j ρ 0 1 = 0 := by simp [minus, tilt]

@[simp] theorem plus_zero (ρ) : plus j ρ 0 1 = 0 := by simp [plus, tilt]

structure Rule where
  c : ℝ
  rep : Irrep G
  form : Mat rep →ₗ[ℝ] ℝ
  small (a : ℝ) (g : G) : |a| ≤ 1 / 4 → |c * a + form (minus j rep a g)| < 1 / 4

variable {j}

noncomputable def Rule.eval (r : Rule j) (a : ℝ) (g : G) : ℝ := r.c * a + r.form (minus j r.rep a g)

variable (k : ℕ → ℕ) (r : ℕ → Rule j)

structure Law {Ω : Type*} (M : Mean Ω) (a : ℕ → Ω → ℝ) (ℓ : ℕ → Ω → G) : Prop where
  le (i) : k i ≤ i
  small (i x) : |a i x| ≤ 1 / 4
  first : HasSecondFourthMomentBounds M (a 0)
  unit : M.E (a 0 * a 0) = 1
  succ (i x) : a (i + 1) x = (r i).eval (a (k i) x) (ℓ (k i) x)
  mean (i) : a i ∈ M.null.set
  harmonic (ρ i) : M.Zero fun x => minus j ρ (a i x) (ℓ i x)
  pair (ρ) {i l} : l < i → M.Zero fun x => minus j ρ (a i x) (ℓ i x) * plus j ρ (a l x) (ℓ l x) + plus j ρ (a l x) (ℓ l x) + minus j ρ (a i x) (ℓ i x)

end GaussianFoundations.Laurent.Clifford
