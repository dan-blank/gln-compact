import GaussianModel.Foundations.Motives.GaloisMarks.UniformErrorLevels

noncomputable section
namespace GaussianFoundations.Motives.Marks
open MeasureTheory Set Real Filter Topology
open Integers (PrimePlace placesOver window primesIn log_prime_pos prime_pos weight_pos)
open scoped BigOperators
variable {L : Lin} [World L] [Sheaves L] [Places L] [Locals L] {D : PrimeDivisors L Nat.Primes} {G : Type} [Group G] [Fintype G]
  {w n : ℕ} {a b e d h H ℓ ξ ξ' ξ₀ P M x ε : ℝ} {X : L.Sub Unit} {v : L.Place} {ω : PrimePlace L} {p : Nat.Primes}

theorem excess_redAt_aut_smul (r : RegularPlace v) (p : 0 < a) (τ : Aut L) (X Y : L.Sub Unit) :
    exc (redAt v a (τ • X)) (redAt v a (τ • Y)) = exc (redAt v a X) (redAt v a Y) := by
  have := Aut.locDist_smul τ v a X Y
  rw [r.locDist_eq p, r.locDist_eq p] at this; simpa [dist_eq_two_mul_excess] using this

namespace Setup
variable (A : Setup D G)

def value (w : ℕ) (ξ ℓ H : ℝ) (X : L.Sub Unit) : ℝ := (𝔼 g, exc X (A.K w ξ ℓ H g)) / co G w ℓ H

def spill (w : ℕ) (ξ ℓ H τ : ℝ) (X : L.Sub Unit) : ℝ := (𝔼 g, exc X (A.K w ξ ℓ H g ⊔ A.Y ξ g τ)) / co G w ℓ H

def fill (w : ℕ) (ξ ℓ H : ℝ) (X : L.Sub Unit) (v : L.Place) (a : ℝ) : ℝ := (𝔼 g, exc (redAt v a X) (redAt v a (A.K w ξ ℓ H g))) / co G w ℓ H

def gap (h ξ : ℝ) (k : ℕ) (ω : PrimePlace L) : ℝ := flagDist ω.2 (D.thick h (ξ - A.t) ω) (A.Y ξ 1) (A.Y (ξ + k * log ω.1) (A.F ω ^ k))

structure IsGrid (d : ℝ) (n : ℕ) (τ : ℕ → ℝ) : Prop where
  pos : 0 < d
  mem (k : ℕ) : τ k ∈ Icc (-(2 * A.b) - d + k * d) (-(2 * A.b) + k * d)
  long : 4 * A.b ≤ n * d

variable {A}

variable [Averages L]

omit [Fintype G] in
theorem IsGrid.flagDist {τ} (i : A.IsGrid d n τ) (k : A.BoundsData M) (f : Beyond M ξ) (f' : Beyond M ξ') (r : RegularPlace v) (p : 0 < a) (g u) :
    |flagDist v a (A.Y ξ 1) (A.Y ξ' u) - 2 * (d * ∑ j ∈ .range n, exc (redAt v a (A.Y ξ g (τ j))) (redAt v a (A.Y ξ' (g * u) (τ j))))| ≤ 4 * d := by
  have s {ξ} (f : Beyond M ξ) (g) := ((k.markingAverage_lawSupportedIn f g).map (redMap v a)).mono (Icc_subset_Icc_right (by linarith [i.long] : 2 * A.b ≤ -(2 * A.b) + n * d))
  rw [← Aut.flagDist_smul (A.γ g), A.smul_Y, A.smul_Y, mul_one, r.flagDist_eq p]
  exact (rounds_of_mem i.mem _).dist (by simp) (rounds_of_mem i.mem _) i.pos.le (s f _) (s f' _) (by simp [(isSpec_redMap v a).mean])

theorem crossing_step (o : A.Fine ω) (f : Fits w ℓ H) (p : 0 < h) (l : 4 * h ≤ H) (ξ τ X) (k : ℕ) :
    exc (redAt ω.2 (D.thick h (ξ - A.t) ω) (A.Y ξ 1 τ)) (redAt _ _ (A.Y (ξ + k * log ω.1) (A.F ω ^ k) τ)) ≤
      2 * (A.spill w ξ ℓ H τ X + A.spill w (ξ + k * log ω.1) ℓ H τ X + (rk (A.Y ξ 1 τ) - A.fill w ξ ℓ H X ω.2 (D.thick h (ξ - A.t) ω))) := by
  have a := thick_pos o.1 p (ξ - A.t)
  have f' : Fits w ℓ (H / 2) := ⟨f.pos, f.le, by linarith, by linarith [f.thin]⟩
  have cross (g) := ((o.iterate f p (by linarith) ξ g k).le o.regular a).trans <| (redAt _ _).mono <|
    have a : 0 < h / 2 ^ k := by positivity
    have b : h / 2 ^ k ≤ h := div_le_self p.le (one_le_pow₀ one_le_two)
    A.K_le (h' := H / 2) _ _ ⟨f.pos, f.le, by linarith, by linarith [f.thin]⟩ f'.thick.le (by linarith) le_rfl le_rfl
  generalize D.thick h (ξ - A.t) ω = α at *; generalize ξ + k * log ω.1 = ξ' at *; generalize A.F ω ^ k = u at *
  have R {ξ g H} (f : Fits w ℓ H) {Z : (Loc ω.2 α).Sub Unit} (z : On A.S Z) : rk (Z ⊔ redAt _ _ (A.K w ξ ℓ H g)) = 1 - (1 - rk Z) * co G w ℓ H := by
    have := rk_sup_add_inf Z (redAt _ _ (A.K w ξ ℓ H g))
    rw [rk_inf_redAt z (On.compl (A.on_K ..) A.disjoint.symm), Spec.rk_eq, A.rk_K _ _ f] at this; linarith
  have on {ξ g} : On A.S (redAt ω.2 α (A.Y ξ g τ)) := on_redAt (A.on_Y ..)
  have E (ξ g) := (redAt ω.2 α).excess_spec_le X (A.K w ξ ℓ H g ⊔ A.Y ξ g τ)
  simp only [redAt_sup_indep (On.indep (A.on_K ..) (A.on_Y ..) A.disjoint)] at E
  have key (g) : exc (redAt ω.2 α (A.Y ξ 1 τ)) (redAt _ _ (A.Y ξ' u τ)) * co G w ℓ H / 2 ≤ exc X (A.K w ξ ℓ H g ⊔ A.Y ξ g τ) +
      exc X (A.K w ξ' ℓ H (g * u) ⊔ A.Y ξ' (g * u) τ) + (rk (A.Y ξ 1 τ) * co G w ℓ H - exc (redAt ω.2 α X) (redAt _ _ (A.K w ξ ℓ H g))) := by
    have lat (x y y' K K' N : (Loc ω.2 α).Sub Unit) (l : K ≤ N) (l' : K' ≤ N) :
        rk (y ⊔ y' ⊔ N) - rk (y' ⊔ N) ≤ exc x (K ⊔ y) + exc x (K' ⊔ y') + (rk (y ⊔ K) - rk K - exc x K) := by
      have u := excess_triangle₄ y (x ⊔ K) (y' ⊔ N)
      grw [excess_sup_le₂, excess_eq_zero₂.2 (le_sup_of_le_right l), excess_mono₃ (le_refl x) (sup_le (le_sup_of_le_right l') le_sup_left : K' ⊔ y' ≤ y' ⊔ N)] at u
      simp only [exc, sup_assoc, show y ⊔ (x ⊔ K) = x ⊔ (K ⊔ y) by ac_rfl, sup_comm y K] at u ⊢; linarith
    have := lat (redAt _ _ X) (redAt _ _ (A.Y ξ g τ)) (redAt _ _ (A.Y ξ' (g * u) τ)) _ _ _ (cross g)
      ((redAt _ _).mono (A.K_le _ _ f f'.thick.le (by linarith) le_rfl le_rfl))
    grw [R f' ((On _).sup on on), R f' on, R f on, E, E] at this
    simp only [Spec.rk_eq, A.rk_K _ _ f, A.rk_Y ξ g, show co G w ℓ (H / 2) = co G w ℓ H / 2 by unfold co; ring] at this
    rw [← excess_redAt_aut_smul o.regular a (A.γ g), A.smul_step, A.smul_step, mul_one, exc, Spec.rk_eq]; linarith
  have := Finset.le_expect Finset.univ_nonempty fun g _ => key g
  simp only [Finset.expect_add_distrib, Finset.expect_sub_distrib, Fintype.expect_const,
    expect_mul_right fun g => exc X (A.K w ξ' ℓ H g ⊔ A.Y ξ' g τ)] at this
  have c := f.co_pos (G := G)
  unfold spill fill; field_simp; linarith

theorem IsGrid.gap_le {τ} (i : A.IsGrid d n τ) (m : A.BoundsData M) (far : Beyond M ξ) (o : A.Fine ω) (f : Fits w ℓ H) (p : 0 < h) (l : 4 * h ≤ H)
    (X : ℕ → L.Sub Unit) (k : ℕ) : A.gap h ξ k ω ≤ 4 * d + 4 * (d * ∑ j ∈ .range n, (A.spill w ξ ℓ H (τ j) (X j) +
      A.spill w (ξ + k * log ω.1) ℓ H (τ j) (X j) + (rk (A.Y ξ 1 (τ j)) - A.fill w ξ ℓ H (X j) ω.2 (D.thick h (ξ - A.t) ω)))) := by
  have := i.pos; have := log_prime_pos ω.1
  have u := (abs_le.1 (i.flagDist m far (far.mono (ξ' := ξ + k * log ω.1) (le_add_of_nonneg_right (by positivity))) o.regular
    (thick_pos o.1 p (ξ - A.t)) 1 (A.F ω ^ k))).2
  grw [one_mul, Finset.sum_le_sum fun j _ => crossing_step o f p l ξ (τ j) (X j) k, ← Finset.mul_sum] at u
  unfold gap; linarith

end Setup
end GaussianFoundations.Motives.Marks
