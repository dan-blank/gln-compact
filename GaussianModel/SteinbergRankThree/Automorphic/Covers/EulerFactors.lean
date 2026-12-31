import GaussianModel.SteinbergRankThree.Automorphic.Defs
import GaussianModel.RankTwo.Automorphic.Covers.LocalFactors.Main
import GaussianModel.RankTwo.Automorphic.Covers.Curve.SymmetricPowers
import GaussianModel.RankTwo.Automorphic.Ideals.BoundaryResidues

noncomputable section

namespace SteinbergRankThree.Analysis.Covers

open NumberField Filter Topology Finset MeasureTheory Automorphic Automorphic.Local GaussianFoundations.HeckeCharacters₂
open ArithmeticFunction (vonMangoldt)

variable {F G : Type} [Field F] [NumberField F] [Group G] [TopologicalSpace G] {f : G → ℂ} {s : ℂ}

open Matrix in
theorem exists_roots (h : IsChar 3 f) (g : G) : ∃ α : Fin 3 → ℂ, (∀ i, ‖α i‖ = 1) ∧ ∀ k : ℕ, f (g ^ k) = ∑ i, α i ^ k := by
  obtain ⟨ρ, -, u, t⟩ := h
  simp only [← t, map_pow]
  replace u := u g
  generalize ρ g = A at u
  let m := (A.trace ^ 2 - (A ^ 2).trace) / 2
  have spec (z) : z ∈ spectrum ℂ A ↔ z ^ 3 - A.trace * z ^ 2 + m * z - A.det = 0 := by
    rw [mem_spectrum_iff_isRoot_charpoly, Polynomial.IsRoot, eval_charpoly]
    refine Eq.congr_left ?_
    simp [m, sq, det_fin_three, trace_fin_three, mul_apply, Fin.sum_univ_three]; ring
  have cube : A ^ 3 = A.trace • A ^ 2 - m • A + A.det • 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [m, pow_succ, det_fin_three, trace_fin_three, mul_apply, Fin.sum_univ_three] <;> ring
  obtain ⟨α, β, γ, e₁, e₂, e₃⟩ : ∃ α β γ, A.trace = α + β + γ ∧ m = α * β + α * γ + β * γ ∧ A.det = α * β * γ := by
    obtain ⟨z, k⟩ := spectrum.nonempty_of_isAlgClosed_of_finiteDimensional ℂ A
    obtain ⟨r, e⟩ := IsAlgClosed.exists_eq_mul_self ((A.trace - z) ^ 2 - 4 * (m - z * (A.trace - z)))
    exact ⟨z, (A.trace - z + r) / 2, (A.trace - z - r) / 2, by ring, by linear_combination (-1 / 4) * e, by linear_combination -z / 4 * e - (spec z).1 k⟩
  refine ⟨![α, β, γ], fun i => ?_, fun k => ?_⟩
  · open scoped Matrix.Norms.L2Operator in
    refine spectrum.norm_eq_one_of_unitary u ((spec _).2 ?_)
    rw [e₁, e₂, e₃]; fin_cases i <;> simp <;> ring
  induction k using Nat.strong_induction_on with | _ k ih =>
  obtain _ | _ | _ | k := k
  · simp
  · simp [Fin.sum_univ_three, e₁]
  · simp only [m, e₁] at e₂; simp [Fin.sum_univ_three]; linear_combination -2 * e₂
  rw [pow_add A k 3, cube]
  simp only [mul_add, mul_sub, Matrix.mul_smul, ← pow_add, ← pow_succ]
  simp (disch := omega) [ih, e₁, e₂, e₃, Fin.sum_univ_three]; ring

theorem exists_traces [MeasurableSpace G] [OpensMeasurableSpace G] (W : Weil F G) {d : ℕ} (h : IsChar d f) : ∃ b : (G → ℂ) → Power F → ℂ,
    (∀ {χ}, IsChar 1 χ → ∀ x, ‖b χ x‖ ≤ d) ∧ (∀ {χ}, IsChar 1 χ → ∀ n : ℕ, vonMangoldt n * W.terms (f * χ) (Real.log n) = powerSum (b χ) n) ∧
      (∀ {χ ψ}, W.Matches χ ψ → ψ.Primitive → ∀ x : Power F, ¬x.1.asIdeal ∣ ψ.𝔪 → b χ x = b 1 x * values ψ x) ∧
        ∀ᶠ v in cofinite, ∀ {χ ψ}, W.Matches χ ψ → ψ.Primitive → ∀ k, b χ (v, k) = f (W.Fr v ^ (k : ℕ)) * values ψ (v, k) := by
  obtain ⟨m, sum, hecke, large⟩ := exists_measures W
  have prob x : IsProbabilityMeasure (m x) := by
    obtain ⟨φ, top, k, e⟩ := (unramified W).one_mem
    exact isProbabilityMeasure_iff_real.2 (by simpa [← e] using hecke _ _ k (φ.primitive_of_top top) x)
  obtain ⟨f, rfl⟩ := exists_bounded h
  refine ⟨fun χ x => ∫ g, f g * χ g ∂m x, fun k x => by simpa using norm_integral_le_of_norm_le_const (μ := m x) (.of_forall (h.mul k).norm_le),
    fun k n => ?_, fun {χ ψ} k p x n => ?_, ?_⟩
  · obtain ⟨χ, rfl⟩ := exists_bounded k
    exact (integral_slice W _).symm.trans (sum n (f * χ))
  · obtain ⟨χ, rfl⟩ := exists_bounded k.1
    have one := ψ.norm_eq _ x.1.ne_bot (isCoprime_place.2 n)
    simpa [mul_comm] using integral_mul_eq χ (hecke _ _ k p x) (by simp only [Complex.mul_conj']; simp [k.1.norm_eq, values, one]) f
  filter_upwards [large _ _ h, large _ _ (h.mul h.star)] with v e₁ e₂ χ ψ k p j
  rw [integral_mul_eq f (e₁ j) (e₂ j) χ, hecke _ _ k p]

open scoped Classical

variable (S : Finset (Place F)) {b c : Power F → ℂ} {σ η : ℝ}

def part (b : Power F → ℂ) (s : ℂ) : ℂ := ∑' x : Power F, (if x.1 ∈ S then b x else 0) / (x.2 : ℕ) / (size x : ℂ) ^ s

def major (σ : ℝ) (x : Power F) : ℝ := (if x.1 ∈ S then 1 else 0) / (size x : ℝ) ^ σ

theorem summable_major (p : 0 < σ) : Summable (major S σ) := by
  refine (summable_prod_of_nonneg fun x => by unfold major; positivity).2 ⟨fun v => .mul_left (if v ∈ S then 1 else 0) ?_,
    summable_of_ne_finset_zero (s := S) (by simp +contextual [major])⟩
  refine ((summable_geometric_of_lt_one (by positivity) (inv_lt_one_of_one_lt₀ (Real.one_lt_rpow (Nat.one_lt_cast.2 (one_lt_pnorm v)) p))).comp_injective
    PNat.coe_injective).congr fun k => ?_
  simp [size, Real.rpow_pow_comm]

variable {S}

variable (S)

end SteinbergRankThree.Analysis.Covers
