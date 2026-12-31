import GaussianModel.FormsAsCovers.SheafTests.DivisorAlgebra.TowerFiltration
import GaussianModel.AllRanks.Variety.Product

noncomputable section
namespace FormsAsCovers.Language
open Grand Grand.Variety Filter Topology FormsAsCovers.Tests

variable {K E : Type} [GaussianFoundations.Laurent.OpField K] [AddCommGroup E] [Module ℚ E] {d : ℕ} (X : Variety K E d) {D D' : Val E → ℝ} {Q : ℕ → Val E → ℝ}

structure Above (D : Val E → ℝ) (Q : ℕ → Val E → ℝ) : Prop where
  polytope (n) : IsPolytope (Q n)
  lim : ∀ ε > (0 : ℝ), ∀ᶠ n in late, ∀ G, D G ≤ Q n G ∧ Q n G ≤ D G + ε * X.H G

theorem exists_above (h : ∀ ε > (0 : ℝ), ∃ Q, IsPolytope Q ∧ ∀ G, |Q G - D G| ≤ ε * X.H G) : ∃ Q, Above X D Q := by
  choose Q p l using fun n : ℕ => h (1 / (n + 1)) (by positivity)
  refine ⟨fun n => Q n + ((1 / (n + 1) : ℚ) : ℝ) • X.H, fun n => (p n).add (X.polytope.ratCast_smul (by positivity)), fun ε o => ?_⟩
  filter_upwards [(tendsto_one_div_add_atTop_nhds_zero_nat.mono_left Nat.hyperfilter_le_atTop).eventually_le_const (half_pos o)] with n small G
  have a := abs_le.1 (l n G); have b := mul_le_mul_of_nonneg_right small (X.H_nonneg G)
  push_cast; dsimp; constructor <;> linarith

variable {X} in
theorem Above.smul (h : Above X D Q) {c : ℝ} (p : 0 ≤ c) : ∃ Q, Above X (c • D) Q := exists_above X fun ε o => by
  obtain ⟨δ, δ0, small⟩ := exists_pos_mul_lt (half_pos o) c
  obtain ⟨n, l⟩ := (h.lim δ δ0).exists
  obtain ⟨s, b⟩ := (h.polytope n).toric.exists_abs_le
  choose m _ le using X.absorbs
  obtain ⟨η, η0, tiny⟩ := exists_pos_mul_lt (half_pos o) (2 * ∑ φ ∈ s, max (m φ) (m (-φ)))
  obtain ⟨q, u, v⟩ := exists_rat_btwn (lt_add_of_pos_right c η0)
  refine ⟨(q : ℝ) • Q n, (h.polytope n).ratCast_smul (mod_cast p.trans u.le), fun G => ?_⟩
  have H := X.H_nonneg G
  have b : |Q n G| ≤ 2 * ((∑ φ ∈ s, max (m φ) (m (-φ))) * X.H G) := (b G).trans <| by
    rw [Finset.sum_mul]; gcongr with φ
    rw [max_mul_of_nonneg _ _ H]; exact max_le_max (le φ G) (by simpa using le (-φ) G)
  calc |q * Q n G - c * D G| = |(q - c) * Q n G + c * (Q n G - D G)| := by ring_nf
    _ ≤ η * |Q n G| + c * (δ * X.H G) := by
      grw [abs_add_le, abs_mul, abs_mul, abs_of_nonneg p, abs_of_pos (sub_pos.2 u), abs_of_nonneg (sub_nonneg.2 (l G).1)]
      gcongr <;> linarith [l G]
    _ ≤ _ := by grw [b]; nlinarith

theorem vol_mono (l : D ≤ D') : X.vol D ≤ X.vol D' := ENNReal.toReal_mono (by simp [X.Rk_Γ]) (QuaternionForms.Rk.mono_left (X.Γ_mono l))

end FormsAsCovers.Language
