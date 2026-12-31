import GaussianModel.FormsAsCovers.MainTheorem.Robustness.Ranks.NearlyRegularModule
import GaussianModel.FormsAsCovers.MainTheorem.Robustness.IrregularityRank

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FormsAsCovers.Summit.Robustness
open CategoryTheory Limits QuaternionForms RamanujanBound RamanujanBound.Axes Filter Topology Finset Transport Ranks
open Language.Thick (coh)
open Transport.Frame (irreg irreg_nonneg)
open Gauged (gauge)
open scoped ENNReal
variable {ι : Type} {𝒰 : Ultrafilter ι} {r K N : ℕ} {m η θ : ℝ}

variable {L : ι → Stage r} {M : ∀ i, (L i).Mod} {Q : ∀ i, (L i).Cx}

variable (𝒰 K η M Q) in
structure Ranks.IsNear : Prop where
  deep : IsDeep 𝒰 Q
  unit : ∀ᶠ i in 𝒰, (L i).κ.unit = ∅
  span : ∃ (T : ∀ i, (L i).Mod) (u : ∀ i, T i ⟶ M i) (v : ∀ i, T i ⟶ coh 0 (Q i)), ∀ᶠ i in 𝒰, ∀ n ∈ Icc 1 K,
    isoError ((u i).app (n • (L i).h)) ≤ η ∧ isoError ((v i).app (n • (L i).h)) ≤ η ∧ irreg (Q i) (n • (L i).h) ≤ η

theorem Ranks.IsNear.rank {t σ} (h : IsNear 𝒰 K η M Q) (pos : 0 < η) (e : Extends 𝒰 K t σ) : ∀ᶠ i in 𝒰, |σ M - t i (Q i)| ≤ (3 * K ^ 2 + 1) * η := by
  obtain ⟨T, u, v, near⟩ := h.span
  obtain ⟨m, b⟩ := (h.deep.isFit K).1
  have fit : IsFit 𝒰 K T ∧ IsFit 𝒰 K M := by
    constructor <;> exact ⟨m + 2 * η, ((b.and near).and h.unit).mono fun i ⟨⟨b, k⟩, z⟩ n l => ⟨by
      linarith [(b n l).1, k n l, abs_le.1 (abs_len_sub_le ((u i).app (n • (L i).h))), abs_le.1 (abs_len_sub_le ((v i).app (n • (L i).h)))], by simp [Kind.Inverts, z]⟩⟩
  have sum {f : ℕ → ℝ} (l : ∀ n ∈ Icc 1 K, f n ≤ η) : ∑ n ∈ Icc 1 K, f n ≤ K * η := (sum_le_card_nsmul _ _ _ l).trans (by simp)
  have one := e.near u fit.1 fit.2 (near.mono fun _ k => sum (k · · |>.1))
  have two := e.near v fit.1 ⟨m, b⟩ (near.mono fun _ k => sum (k · · |>.2.1))
  filter_upwards [near, e.rows h.deep pos] with i k l
  have := mul_le_mul_of_nonneg_left (sum (k · · |>.2.2)) K.cast_nonneg
  rw [abs_le] at *; constructor <;> linarith

end FormsAsCovers.Summit.Robustness
