import GaussianModel.Foundations.Motives.GaloisMarks.FarImages
import GaussianModel.Foundations.Motives.GaloisMarks.Sections
import GaussianModel.Foundations.Motives.GaloisMarks.GridRounding

noncomputable section
namespace GaussianFoundations.Motives.Marks.Setup
open MeasureTheory Set Real Filter Topology
open Integers (PrimePlace placesOver window primesIn log_prime_pos prime_pos weight_pos)
open scoped BigOperators
variable {L : Lin} [World L] [Sheaves L] [Places L] {D : PrimeDivisors L Nat.Primes} {G : Type} [Group G] (A : Setup D G)
  {w : ℕ} {e d h h' ℓ ξ ξ' ξ₀ P τ s x : ℝ} {X : L.Sub Unit}

structure Scale (w : ℕ) (e : ℝ) : Prop where
  data : A.BoundsData e⁻¹
  width : w = e⁻¹ ^ 7

def Steady (w : ℕ) (e τ s : ℝ) : Prop := ∀ ⦃ξ⦄, Beyond (w ^ 5) ξ → ∀ g x, |x| ≤ e ^ 3 → s - e ≤ rk (A.Y ξ g (τ + x)) ∧ rk (A.Y ξ g (τ + x)) ≤ s + e

structure Level [Fintype G] (w : ℕ) (e τ s : ℝ) (X : L.Sub Unit) : Prop extends A.Below w 0 (τ - (w : ℝ)⁻¹) (w : ℝ)⁻¹ X where
  steady : A.Steady w e τ s
  on : On (A.C.sites ∪ A.S) X
  probe {ξ : ℝ} : Beyond (w ^ 5) ξ → (s - 2 * e) * cop G w ≤ 𝔼 g, exc X (A.StripKernel w (w ^ 5) ξ g)
  strips {ξ h : ℝ} : Beyond (w ^ 5) ξ → h ∈ Icc e e⁻¹ → (s - 2 * e) * co G w (e ^ 5 * (1 + e ^ 5)) (h * (1 + e ^ 5)) ≤ 𝔼 g, exc X (A.Kb w (e ^ 5) h ξ g)

variable {A}

theorem BoundsData.scale {n : ℕ} (h : A.BoundsData n) : A.Scale (n ^ 7) (n : ℝ)⁻¹ := ⟨by simpa, by simp⟩

namespace Scale
variable (c : A.Scale w e)
include c

theorem pos : 0 < e := inv_pos.1 c.data.pos
theorem small : e ≤ 10000⁻¹ := le_inv_of_le_inv₀ (by norm_num) c.data.big
theorem le : A.BoundsData w := c.width ▸ c.data.pow 7
theorem inv : (w : ℝ)⁻¹ = e ^ 7 := by simp [c.width]

theorem gap (m n : ℕ) (k : m < n := by norm_num) : 0 < e ^ n ∧ 10000 * e ^ n ≤ e ^ m := ⟨pow_pos c.pos _, by simpa using c.data.inv_gap m n k⟩

theorem short (m : h ∈ Icc e e⁻¹) : Short w (e ^ 5) h :=
  ⟨pow_pos c.pos _, by linarith [c.gap 0 5], by linarith [c.inv, c.gap 5 7], c.pos.trans_le m.1,
    by linarith [c.width, c.data.gap 1 7, m.2, c.data.pos], by linarith [c.inv, c.gap 1 7, m.1]⟩

theorem flat (m : h ∈ Icc e e⁻¹) : h * (1 + e ^ 5) ≤ w ^ 2 * (e ^ 5 * (1 + e ^ 5)) := by
  have := c.pos; grw [m.2, c.width]; field_simp; linarith [c.gap 0 8]

theorem mass_mem (m : h ∈ Icc e e⁻¹) : h * (1 + e ^ 5) * (e ^ 5 * (1 + e ^ 5)) ∈ Icc (w : ℝ)⁻¹ (e ^ 3) := by
  have := c.pos; have := this.trans_le m.1
  constructor
  · grw [c.inv, ← m.1]; linarith [c.gap 6 7, c.gap 0 11, c.gap 0 16]
  · grw [m.2]; field_simp; linarith [c.small, c.gap 0 6, c.gap 0 11]

variable [Averages L] [Fintype G]

variable [Stepanov L]

theorem exists_level (t : A.Steady w e τ s) : ∃ X, A.Level w e τ s X := by
  obtain ⟨X, o, b, p, q⟩ := c.le.exists_sections τ
  have := c.gap 3 7; have := c.gap 1 7; have := c.inv
  refine ⟨X, b, t, o, fun f => le_trans (mul_le_mul_of_nonneg_right ?_ (c.le.fits (c.le.pow 5)).co_pos.le) (p f), fun f m => ?_⟩
  · linarith [t f 1 (w : ℝ)⁻¹ (by rw [abs_of_pos] <;> linarith)]
  obtain ⟨a, b⟩ := c.mass_mem m
  refine le_trans (mul_le_mul_of_nonneg_right ?_ (c.short m).fits.co_pos.le) (q f (c.short m).fits ⟨a, by linarith [c.gap 0 3]⟩)
  linarith [t f 1 _ ((abs_of_pos (by linarith)).trans_le b)]

end Scale

variable (L) in
structure Leaves where
  τ : ℕ → ℝ
  X : ℕ → L.Sub Unit
  z : ℕ → L.Sub Unit
  r : ℕ → ℝ
  neutral (k) : Neutral (z k)
  mem (k) : r k ∈ Icc 0 1

variable (A) (B : Leaves L)

@[simp] def onStrips (w : ℕ) (δ h ξ : ℝ) (g : G) : Kind × ℕ → L.Sub Unit
  | (.lower, k) => A.Y ξ g (B.τ k)
  | (.upper, k) => B.X k
  | (.test, k) => B.z k
  | (.twist, k) => A.K w ξ (δ * (1 + δ)) (B.r k * h + h * δ) g

variable [Locals L]

@[simp] def atPlace (h ξ : ℝ) (g : G) (ω : PrimePlace L) : Kind × ℕ → (Loc ω.2 (D.thick h (ξ - A.t) ω)).Sub Unit
  | (.lower, k) => redAt _ _ (A.Y ξ g (B.τ k))
  | (.upper, k) => redAt _ _ (A.Y (ξ + log ω.1) (g * A.F ω) (B.τ k))
  | (.test, k) => redAt _ _ (B.z k)
  | (.twist, k) => twistAt _ _ (D.thick (B.r k * h) (ξ - A.t) ω)

variable [Fintype G]

variable {A} [Averages L] [Stepanov L]

end GaussianFoundations.Motives.Marks.Setup
