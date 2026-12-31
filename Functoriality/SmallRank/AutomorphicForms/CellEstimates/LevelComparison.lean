import Functoriality.SmallRank.AutomorphicForms.CellEstimates.SUnitCharacters
import Functoriality.SmallRank.AutomorphicForms.CellEstimates.VanishingMoments
section
open NumberField IsDedekindDomain
noncomputable section
namespace CellEstimates

theorem interp' {K : ℕ} (hK : 1 ≤ K) (ι : Type) [Fintype ι] : ∃ C : ℝ, 0 < C ∧
    ∀ (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] (G : V → ℂ) (b : ι → V) (x : V)
      (h B ε : ℝ) (t : ι → ℝ), ContDiff ℝ K G → 0 ≤ h → (∀ j, ‖b j‖ ≤ h) →
      (∀ j, t j ∈ Set.Icc (0 : ℝ) 1) →
      (∀ i ≤ K, ∀ y ∈ Metric.closedBall x (Fintype.card ι * K * h), ‖iteratedFDeriv ℝ i G y‖ ≤ B) →
      (∀ k : ι → ℕ, (∀ j, k j ≤ K) → ‖G (x + ∑ j, (k j : ℝ) • b j)‖ ≤ ε) →
      ‖G (x + ∑ j, t j • b j)‖ ≤ C * (ε + h ^ K * B) := by
  obtain ⟨C, hC, H⟩ := interp hK (Fintype.card ι)
  refine ⟨C, hC, fun V _ _ G b x h B ε t hG hh hb ht hB hε => ?_⟩
  set e := Fintype.equivFin ι
  have := H V G (fun j => b (e.symm j)) x h B ε (fun j => t (e.symm j)) hG hh (fun _ => hb _)
    (fun _ => ht _) hB fun k => by
      have := hε (fun j => k (e j)) fun j => Nat.lt_succ_iff.1 (k _).2
      rw [← e.symm.sum_comp] at this
      simpa using this
  rwa [e.symm.sum_comp (fun j => t j • b j)] at this

theorem norm_sum_smul_le {V ι : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
    (b : ι → V) (t : ι → ℝ) {h T : ℝ} (hb : ∀ j, ‖b j‖ ≤ h) (ht : ∀ j, 0 ≤ t j ∧ t j ≤ T) :
    ‖∑ j, t j • b j‖ ≤ Fintype.card ι * T * h := by
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (g := fun _ => T * h) fun j _ => ?_).trans
    (by simp [mul_assoc]))
  rw [norm_smul, Real.norm_of_nonneg (ht j).1]
  exact mul_le_mul (ht j).2 (hb j) (norm_nonneg _) ((ht j).1.trans (ht j).2)

variable {F : Type} [Field F] [NumberField F]

variable {S : Finset (FinitePrime F)} {n : ℕ} {P : Type} [TopologicalSpace P] {sz : P → ℝ}
    {c : (Fin n → F) → P → ℂ} {C₀ C₃ : ℝ} {i₀ K : ℕ} {ε b'' C M : ℝ}

theorem mesh_le {d n₀ : ℕ} {N N' C₁ m : ℝ} (hN : 1 ≤ N) (hN' : 0 ≤ N') (h2 : N' ≤ N ^ 2) (hε : 0 ≤ ε)
    (hC₃ : 1 ≤ C₃) (hC₁ : 1 ≤ C₁) (hεd : 2 * ε * n₀ ≤ (d : ℝ)⁻¹ / 2)
    (hm : m ≤ C₁ * (C₃ * N' ^ ε) ^ n₀) :
    m * (N ^ (d : ℝ)⁻¹)⁻¹ ≤ C₁ * C₃ ^ n₀ * N ^ (-((d : ℝ)⁻¹ / 2)) := by
  have hN0 : 0 < N := by linarith
  have h3 : (N' ^ ε) ^ n₀ ≤ N ^ ((d : ℝ)⁻¹ / 2) := by
    calc _ ≤ ((N ^ 2) ^ ε) ^ n₀ := by gcongr
      _ = N ^ (2 * ε * n₀) := by
        rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul hN0.le,
          ← Real.rpow_mul hN0.le]; norm_num
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hN hεd
  calc _ ≤ C₁ * (C₃ ^ n₀ * N ^ ((d : ℝ)⁻¹ / 2)) * (N ^ (d : ℝ)⁻¹)⁻¹ := by
        gcongr; refine hm.trans ?_; rw [mul_pow]; gcongr
    _ = _ := by
        rw [← Real.rpow_neg hN0.le, mul_assoc, mul_assoc, ← Real.rpow_add hN0, mul_assoc]
        congr 3; ring

end CellEstimates
end
end
section
open NumberField IsDedekindDomain Filter Topology
noncomputable section
namespace CellEstimates

theorem exists_limit {X : Type} [TopologicalSpace X] (f : ℕ → X → ℂ) (w : X → ℝ) {C : ℝ}
    (hf : ∀ i, Continuous (f i)) (hw : Continuous w) (hw0 : ∀ x, 0 < w x)
    (h0 : ∀ x, ‖f 0 x‖ ≤ C * w x) (h1 : ∀ i x, ‖f (i + 1) x - f i x‖ ≤ C * w x * (1 / 2) ^ i) :
    ∃ g : X → ℂ, Continuous g ∧ (∀ x, Tendsto (fun i => f i x) atTop (𝓝 (g x))) ∧
      ∀ x, ‖g x‖ ≤ 3 * C * w x := by
  set u : ℕ → X → ℂ := fun i x => (f (i + 1) x - f i x) / w x with hu
  have hw' : ∀ x, (w x : ℂ) ≠ 0 := fun x => by exact_mod_cast (hw0 x).ne'
  have hb : ∀ i x, ‖u i x‖ ≤ C * (1 / 2) ^ i := fun i x => by
    simp only [hu]
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (hw0 x).le, div_le_iff₀ (hw0 x)]
    exact (h1 i x).trans (le_of_eq (by ring))
  have hs : HasSum (fun i : ℕ => C * (1 / 2 : ℝ) ^ i) (C * 2) := hasSum_geometric_two.mul_left C
  refine ⟨fun x => f 0 x + w x * ∑' i, u i x, (hf 0).add ((Complex.continuous_ofReal.comp hw).mul
    (continuous_tsum (fun i => ((hf _).sub (hf _)).div (Complex.continuous_ofReal.comp hw) hw')
      hs.summable hb)), fun x => ?_, fun x => ?_⟩
  · have := (((Summable.of_norm_bounded hs.summable fun i => hb i x).hasSum.tendsto_sum_nat).const_mul
      (w x : ℂ)).const_add (f 0 x)
    refine this.congr fun N => ?_
    simp only [hu]
    rw [← Finset.sum_div, mul_div_cancel₀ _ (hw' x), Finset.sum_range_sub (fun i => f i x)]
    ring
  · refine (norm_add_le _ _).trans ?_
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hw0 x).le]
    have := tsum_of_norm_bounded hs fun i => hb i x
    nlinarith [h0 x, mul_le_mul_of_nonneg_left this (hw0 x).le]

variable {F : Type} [Field F] [NumberField F] {S : Finset (FinitePrime F)}

end CellEstimates
end
end
