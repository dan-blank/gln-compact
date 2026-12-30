module
public import AbcConjecture.NumberFields.ThetaHeights.Level.Defs
public import AbcConjecture.NumberFields.ThetaHeights.ThetaSeries.DominantTerm
public import AbcConjecture.NumberFields.ThetaHeights.ThetaForms.Defs

@[expose] public section

noncomputable section

namespace AbcNumberFields.ThetaHeights

def LevelGood (g : ℕ) (c : ℝ) (M : ℕ) : Prop :=
  0 < c ∧ 0 < M ∧ 4 ∣ M ∧ (∀ g' ≤ g, ReducesTo g' M c) ∧ AnalyticGood g c M ∧ AnalyticGood g c (M / 2)

theorem LevelGood.pos_c {g M : ℕ} {c : ℝ} (h : LevelGood g c M) : 0 < c := h.1

theorem LevelGood.pos {g M : ℕ} {c : ℝ} (h : LevelGood g c M) : 0 < M := h.2.1

theorem LevelGood.reducesTo {g M : ℕ} {c : ℝ} (h : LevelGood g c M) {g' : ℕ} (hg : g' ≤ g) :
    ReducesTo g' M c := h.2.2.2.1 g' hg

theorem LevelGood.analyticGood {g M : ℕ} {c : ℝ} (h : LevelGood g c M) : AnalyticGood g c M := h.2.2.2.2.1

theorem ReducesTo.anti {g M : ℕ} {c c' : ℝ} (h : ReducesTo g M c) (hc : c' ≤ c) : ReducesTo g M c' :=
  fun τ hτ => (h τ hτ).imp fun _ hΓ => SiegelSet.anti hc hΓ

theorem LevelGood.mono {g g' M : ℕ} {c : ℝ} (h : LevelGood g c M) (hg : g' ≤ g) : LevelGood g' c M := by
  obtain ⟨hc, hM, h4, hr, ha, ha2⟩ := h
  exact ⟨hc, hM, h4, fun g'' hg'' => hr g'' (hg''.trans hg), ha.mono hg le_rfl, ha2.mono hg le_rfl⟩

theorem analyticGood_of_le {g D M : ℕ} (hD : 0 < D) (hM : levelAt g D ≤ M) : AnalyticGood g (1 / D) M := by
  intro g' hg'
  have hpow : 3 ^ (g' + 16 * g' * D ^ 2) ≤ 3 ^ (g + 16 * g * D ^ 2) :=
    Nat.pow_le_pow_right (by norm_num) (by gcongr)
  have hle : levelAt g' D ≤ M := le_trans (by unfold levelAt; gcongr; exact detDenom_mono hg') hM
  have he : 0 < detDenom g' := lt_of_lt_of_le (by norm_num) (two_le_detDenom g')
  refine ⟨classMomentGood_of_le (g := g') hD he hle, radicalGood_of_le (g := g') hD (le_trans ?_ hle)⟩
  unfold levelAt
  have h1 : 4 * 3 ^ (g' + 16 * g' * D ^ 2) * D ^ 2 ≤ 48 * 3 ^ (g' + 16 * g' * D ^ 2) * D ^ 6 := by
    gcongr <;> norm_num
  have h2 : 48 * 3 ^ (g' + 16 * g' * D ^ 2) * D ^ 6 ≤ 48 * 3 ^ (g' + 16 * g' * D ^ 2) * D ^ 6 * detDenom g' :=
    Nat.le_mul_of_pos_right _ he
  omega

end AbcNumberFields.ThetaHeights
