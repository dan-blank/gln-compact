import AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorWeights.ThickLeafFunctions.Components
import AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataSplitting.HolomorphicFunctions.MonomialSeries

set_option autoImplicit false

namespace AbsoluteGrothendieck.OpenSubgroupModule.CoboundaryClassNorm
open AbsoluteGrothendieck.T0 AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.KummerTheory Filter Topology
noncomputable section

variable {p : ℕ} [Fact p.Prime] {CC : Type} [NontriviallyNormedField CC] {m h : ℕ}
  {β : Fin (m + 1) → (Fin h → ℤ_[p]) → CC} {r : Fin (m + 1) → ℝ}
  [IsUltrametricDist CC] [CharZero CC] {io : ℂ_[p] →+* CC} {Ξ : Fin (m + 1) → Finset (Fin h → ℤ_[p])}
  [CompleteSpace CC]

theorem exists_gaussLe_hasSum_coeff (hr : ∀ i, 0 < r i) {ι : Type} (u : ι → PS m CC) (b : ι → ℝ) (hu : ∀ d, HasGaussNormLe r (u d) (b d))
    (hb : Tendsto b cofinite (𝓝 0)) {B : ℝ} (hB : 0 ≤ B) (hbB : ∀ d, b d ≤ B) :
    ∃ G : PS m CC, HasGaussNormLe r G B ∧ ∀ I, HasSum (fun d => MvPowerSeries.coeff I (u d)) (MvPowerSeries.coeff I G) := by
  have hP : ∀ I : Fin (m + 1) →₀ ℕ, 0 < ∏ i, r i ^ I i := fun I => Finset.prod_pos fun k _ => pow_pos (hr k) _
  have hs : ∀ I, Summable fun d => MvPowerSeries.coeff I (u d) := fun I => by
    refine NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero ?_
    have := hb.div_const (∏ i, r i ^ I i)
    rw [zero_div] at this
    exact squeeze_zero_norm (fun d => (le_div_iff₀ (hP I)).mpr ((hu d).2 I)) this
  let G : PS m CC := fun I => ∑' d, MvPowerSeries.coeff I (u d)
  have key : ∀ I C, 0 ≤ C → (∀ d, ‖MvPowerSeries.coeff I (u d)‖ * ∏ i, r i ^ I i ≤ C) →
      ‖MvPowerSeries.coeff I G‖ * ∏ i, r i ^ I i ≤ C := fun I C hC hd =>
    (le_div_iff₀ (hP I)).mp (W71.Fn.fn_tsum_le (hs I) (div_nonneg hC (hP I).le)
      fun d => (le_div_iff₀ (hP I)).mpr (hd d))
  refine ⟨G, ⟨?_, fun I => key I B hB fun d => ((hu d).2 I).trans (hbB d)⟩, fun I => (hs I).hasSum⟩
  unfold MvPowerSeries.IsRestricted
  simp only [finsupp_prod_pow_eq_prod]
  refine tendsto_order.mpr ⟨fun a ha => Eventually.of_forall fun I =>
    ha.trans_le (mul_nonneg (norm_nonneg _) (hP I).le), fun ε hε => ?_⟩
  have hfin : {d | ¬ b d < ε / 2}.Finite := eventually_cofinite.mp ((tendsto_order.mp hb).2 _ (half_pos hε))
  have hev : ∀ᶠ I : Fin (m + 1) →₀ ℕ in cofinite, ∀ d ∈ {d | ¬ b d < ε / 2},
      ‖MvPowerSeries.coeff I (u d)‖ * ∏ i, r i ^ I i < ε / 2 := by
    refine (eventually_all_finite hfin).mpr fun d _ => ?_
    have h1 := (hu d).1
    unfold MvPowerSeries.IsRestricted at h1
    simp only [finsupp_prod_pow_eq_prod] at h1
    exact (tendsto_order.mp h1).2 _ (half_pos hε)
  refine hev.mono fun I hI => (key I _ (half_pos hε).le fun d => ?_).trans_lt (half_lt_self hε)
  by_cases hd : b d < ε / 2
  · exact ((hu d).2 I).trans hd.le
  · exact (hI d hd).le

omit [IsUltrametricDist CC] [CharZero CC] [CompleteSpace CC] in
theorem hasSum_coeff_mul_left {ι : Type} (e : PS m CC) {u : ι → PS m CC} {G : PS m CC}
    (hu : ∀ I, HasSum (fun d => MvPowerSeries.coeff I (u d)) (MvPowerSeries.coeff I G)) (I : Fin (m + 1) →₀ ℕ) :
    HasSum (fun d => MvPowerSeries.coeff I (e * u d)) (MvPowerSeries.coeff I (e * G)) := by
  classical
  simp only [MvPowerSeries.coeff_mul]
  exact hasSum_sum fun q _ => (hu q.2).mul_left _

theorem HLe_tsum (S : thickLeafComponentSetting io β r Ξ) {ι : Type} (F : ι → PS m CC) (b : ι → ℝ) (hb0 : ∀ d, 0 ≤ b d)
    (hF : ∀ d, HLe β r (F d) (b d)) (hb : Tendsto b cofinite (𝓝 0)) {B : ℝ} (hB : 0 ≤ B) (hbB : ∀ d, b d ≤ B) :
    ∃ (G : PS m CC) (u : ι → (Fin (m + 1) → Fin h → ℤ_[p]) → PS m CC) (g : (Fin (m + 1) → Fin h → ℤ_[p]) → PS m CC),
      HLe β r G B ∧ (∀ I, HasSum (fun d => MvPowerSeries.coeff I (F d)) (MvPowerSeries.coeff I G)) ∧
      (∀ d, isComponentDecomposition β r Ξ (F d) (u d)) ∧ isComponentDecomposition β r Ξ G g ∧ ∀ a ∈ Fintype.piFinset Ξ, ∀ I,
        HasSum (fun d => MvPowerSeries.coeff I (u d a)) (MvPowerSeries.coeff I (g a)) := by
  choose u hu hub using fun d => exists_componentDecomposition_gaussLe S (hb0 d) (hF d)
  choose! g hg hgs using fun a (ha : a ∈ Fintype.piFinset Ξ) =>
    exists_gaussLe_hasSum_coeff S.pos (fun d => u d a) b (fun d => hub d a ha) hb hB hbB
  refine ⟨∑ a ∈ Fintype.piFinset Ξ, ex (fun i => β i (a i)) * g a, u, g, ⟨_, g, rfl, hg⟩, fun I => ?_, hu,
    ⟨rfl, fun a ha => (hg a ha).1⟩, hgs⟩
  rw [map_sum]
  refine (hasSum_sum fun a ha => hasSum_coeff_mul_left (ex fun i => β i (a i)) (hgs a ha) I).congr_fun fun d => ?_
  rw [(hu d).1, map_sum]

theorem HLe_of_hasSum (S : thickLeafComponentSetting io β r Ξ) {ι : Type} (F : ι → PS m CC) (b : ι → ℝ) (hb0 : ∀ d, 0 ≤ b d)
    (hF : ∀ d, HLe β r (F d) (b d)) (hb : Tendsto b cofinite (𝓝 0)) {B : ℝ} (hB : 0 ≤ B) (hbB : ∀ d, b d ≤ B)
    {G : PS m CC} (hG : ∀ I, HasSum (fun d => MvPowerSeries.coeff I (F d)) (MvPowerSeries.coeff I G)) :
    HLe β r G B := by
  obtain ⟨G', -, -, h1, h2, -⟩ := HLe_tsum S F b hb0 hF hb hB hbB
  rwa [show G = G' from MvPowerSeries.ext fun I => (hG I).unique (h2 I)]

end
end AbsoluteGrothendieck.OpenSubgroupModule.CoboundaryClassNorm
