import AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafBundles.ClassDecomposition.DecompositionTower.Statement
import AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafBundles.ClassDecomposition.LimitClasses.ProjectorRefinement
import AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafBundles.ClassDecomposition.LimitClasses.GrowthRestriction

namespace AbsoluteGrothendieck.LeafBundles.ClassDecomposition

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.Stmt AbsoluteGrothendieck.PadicPeriodAnalysis.Stmt.Split AbsoluteGrothendieck.PadicPeriodAnalysis.LeafBundleTheorem MvPowerSeries

noncomputable section

variable {p : ℕ} [Fact p.Prime] {Cp : Type} [NontriviallyNormedField Cp]
    [IsUltrametricDist Cp] [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp]
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MulSemiringAction G Cp]
    {S : W4Base p Cp G} {L : LeafData S} {Y : leafFunctionData S L}

theorem levelDiscRadius_eq (Y : leafFunctionData S L) (j : ℕ) :
    levelDiscRadius Y j = (p : ℝ) * (((p : ℝ)⁻¹) ^ j * ‖Y.cs‖) := by
  unfold levelDiscRadius
  rw [norm_mul, norm_pow, S.norm_p]

theorem levelDiscRadius_pos (Y : leafFunctionData S L) (j : ℕ) : 0 < levelDiscRadius Y j := by
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  rw [levelDiscRadius_eq]
  exact mul_pos hp (mul_pos (pow_pos (inv_pos.2 hp) _) (norm_pos_iff.2 Y.cs_ne))

theorem levelDiscRadius_succ_le (Y : leafFunctionData S L) (j : ℕ) : levelDiscRadius Y (j + 1) ≤ levelDiscRadius Y j := by
  have hp : (1 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).one_le
  rw [levelDiscRadius_eq, levelDiscRadius_eq]
  refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)) (by linarith)
  exact pow_le_pow_of_le_one (inv_nonneg.2 (by linarith)) (inv_le_one_of_one_le₀ hp) (Nat.le_succ j)

theorem levelDiscRadius_tendsto (Y : leafFunctionData S L) :
    Filter.Tendsto (levelDiscRadius Y) Filter.atTop (nhds 0) := by
  have hp : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have h : Filter.Tendsto (fun j : ℕ => ((p : ℝ)⁻¹) ^ j) Filter.atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (inv_nonneg.2 (by linarith)) (inv_lt_one_of_one_lt₀ hp)
  have h2 := (h.mul_const ‖Y.cs‖).const_mul (p : ℝ)
  rw [zero_mul, mul_zero] at h2
  refine h2.congr fun j => ?_
  rw [levelDiscRadius_eq]

theorem common_n (Y : leafFunctionData S L) (j : ℕ) {r : ℝ} (hr : r < 1) :
    ∃ n : ℕ, L.n0 + (j + 1) ≤ n ∧ Y.rho L.n0 ≤ Y.rk (n - j) ∧ Y.rho L.n0 ≤ Y.rk (n - (j + 1)) ∧
      r ≤ Y.rk (n - j) ∧ r ≤ Y.rk (n - (j + 1)) ∧ r ≤ Y.rho n := by
  have h1 : max r (Y.rho L.n0) < 1 := max_lt hr (Y.rho_mem L.n0).2.1
  obtain ⟨m, hm⟩ := Filter.eventually_atTop.1 (Y.rk_tend.eventually (lt_mem_nhds h1))
  refine ⟨m + L.n0 + j + 1, by omega, ?_⟩
  have ha := (hm (m + L.n0 + j + 1 - j) (by omega)).le
  have hb := (hm (m + L.n0 + j + 1 - (j + 1)) (by omega)).le
  have hc := (hm (m + L.n0 + j + 1) (by omega)).le
  refine ⟨(le_max_right _ _).trans ha, (le_max_right _ _).trans hb, (le_max_left _ _).trans ha,
    (le_max_left _ _).trans hb, ((le_max_left _ _).trans hc).trans (rk_le_rho Y _ (by omega))⟩

end

end AbsoluteGrothendieck.LeafBundles.ClassDecomposition
