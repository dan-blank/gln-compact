import ZilberPink.Siegel.HeightBound.AdmissibleAlgebraStatements
set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace SiegelZilberPink.SiegelHeightBound
open Matrix Complex Filter Topology Metric
open SiegelZilberPink.AxSchanuelOnArc (NN SymmetricCoordinateSpace sym upperTriangleCoords HS actV SiegelComplexStructureOfCoords spR AdR Fib Tot actF IsCov UpperHalfPlaneSet₃ kap Normal)
open MvPolynomial (eval)
variable {g : ℕ}

theorem geo_sym (j2 : AxSchanuelOnArc.J2) (γ : Sp g) {v : SymmetricCoordinateSpace g} (hv : v ∈ HS g) : sym (actV γ v) = act γ.1 (sym v) := by
  obtain ⟨h1, -, h2, -⟩ := (j2 g).2.2.2 γ v hv
  rw [← fromBlocks_toBlocks (spR ℂ γ), fromBlocks_mul_fromRows, fromRows_mul] at h2
  have h3 := congrArg toRows₁ h2
  simp only [toRows₁_fromRows, Matrix.mul_one] at h3
  exact (mul_nonsing_inv_cancel_right _ _ h1.isUnit).symm.trans (congrArg (· * (den γ.1 (sym v))⁻¹) h3.symm)

theorem geo_cont : Continuous (sym (g := g)) := continuous_matrix fun i j => by
  simp only [sym, of_apply]
  split_ifs <;> exact continuous_apply _

theorem geo_frac {G : Type} [Group G] {K c c' : ℕ} {lam : G → Prop} (h : Frac K c lam) (hc : c ≤ c') : Frac K c' lam :=
  h.imp fun _ h γ => (h γ).trans hc

theorem geo_small {τ : Pt g} {Y Y' : ℝ} (h : Small τ Y) (hY : Y ≤ Y') : Small τ Y' := by
  obtain ⟨𝔫, N, h1, h2, h3, h4, h5⟩ := h
  exact ⟨𝔫, N, h1, h2, h3, h4, h5.trans hY⟩

theorem geo_prod {n : ℕ} {B : ℝ} (p p' : Fin n → ℕ → Prop)
    (h : ∀ i, ∃ Nb : ℕ, 0 < Nb ∧ (Nb : ℝ) ≤ Real.exp B ∧ ∀ l : ℕ, l.Prime → ¬ l ∣ Nb → p i l)
    (h' : ∀ i, ∃ Nb : ℕ, 0 < Nb ∧ (Nb : ℝ) ≤ Real.exp B ∧ ∀ l : ℕ, l.Prime → ¬ l ∣ Nb → p' i l) :
    ∃ Nb : ℕ, 0 < Nb ∧ (Nb : ℝ) ≤ Real.exp (n * (2 * B)) ∧ ∀ l : ℕ, l.Prime → ¬ l ∣ Nb → ∀ i, p i l ∧ p' i l := by
  choose a a1 a2 a3 using h
  choose b b1 b2 b3 using h'
  refine ⟨∏ i, a i * b i, Finset.prod_pos fun i _ => mul_pos (a1 i) (b1 i), ?_, fun l hl hd i => ?_⟩
  · rw [Nat.cast_prod, Real.exp_nat_mul]
    refine (Finset.prod_le_prod₀ (g := fun _ => Real.exp (2 * B)) (fun i _ => Nat.cast_nonneg _)
      fun i _ => ?_).trans_eq (by simp)
    rw [Nat.cast_mul, two_mul, Real.exp_add]
    exact mul_le_mul (a2 i) (b2 i) (Nat.cast_nonneg _) (Real.exp_pos _).le
  · have := Finset.dvd_prod_of_mem (fun i => a i * b i) (Finset.mem_univ i)
    exact ⟨a3 i l hl fun h => hd ((h.mul_right _).trans this), b3 i l hl fun h => hd ((h.mul_left _).trans this)⟩

end SiegelZilberPink.SiegelHeightBound
