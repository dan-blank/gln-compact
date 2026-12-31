import GaussianModel.FormsAsCovers.HallTheorem.ThickModules.Defs
import GaussianModel.FormsAsCovers.HallTheorem.ThickModules.FinitePointEvaluation
import GaussianModel.AllRanks.Variety.NarrowDenominators

noncomputable section

namespace FormsAsCovers.Hall

open GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Set Filter Topology Pad
open GaussianFoundations.TestsBoundedBy (even odd)

variable {K F L E : Type} [OpField K] [OpField F] [OpField L] [AddCommGroup E] [Module ℚ E] {X : Pads K E} {D D' : Val E → ℝ} {δ ε t : ℝ}
  {T : Set GaussianFoundations.Site}

variable (X) in
def Padded (D : Val E → ℝ) (t δ : ℝ) (s : X.Lim) : Prop := ∃ T₀ : Set GaussianFoundations.Site, T₀.Countable ∧ ∀ T ⊇ T₀, T.Countable →
  Nonempty (PointEvaluationData (cst X) T δ s {α ∈ X.𝒜 (t • X.H) | Lies Tᶜ α} {β ∈ X.𝒜 (D + t • X.H) | Lies Tᶜ β})

theorem Pad.PointEvaluationData.move {c : K →+* F} {s : F} {A B} (d : PointEvaluationData c T δ s A B) (φ : F →+* L) {τ y : L} (unit : IsUnit τ) (comm : Commute (φ s) τ)
    {A' B' : Set L} (hA : ∀ a ∈ A, ∃ α ∈ A', y ∣ τ * φ a - α) (hB : ∀ b ∈ B, ∃ β ∈ B', y ∣ τ * φ b - β) (l : δ + 2 * ‖y‖ ≤ ε) :
    Nonempty (PointEvaluationData (φ.comp c) T ε (φ s) A' B') := by
  choose α mα dα using fun i => hA _ (d.α_mem i)
  choose β mβ dβ using fun i => hB _ (d.β_mem i)
  refine ⟨{ d with α, β, α_mem := mα, β_mem := mβ, small := ?_, large := ?_ }⟩
  · obtain ⟨y₀, l₀, h⟩ := d.small
    obtain ⟨w, dvd, small⟩ := exists_dvd_all .univ ![τ * φ y₀, φ s * y, y]
    simp only [Fin.sum_univ_three, Matrix.cons_val] at small
    refine ⟨w, by linarith [rank_mul_le_right τ (φ y₀), rank_mul_le_right (φ s) y, norm_hom φ y₀], fun x e => ?_⟩
    convert dvd_add ((dvd 0 (by simp)).trans (mul_dvd_mul_left τ (map_dvd φ (h x e)))) (Finset.dvd_sum (s := .univ) fun i _ =>
      (dvd_sub ((dvd 2 (by simp)).trans (dβ i)) ((dvd 1 (by simp)).trans (mul_dvd_mul_left (φ s) (dα i)))).mul_right (φ (c (x i)))) using 1
    rw [map_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [map_mul, map_sub, RingHom.comp_apply, mul_sub, sub_mul, mul_assoc, comm.left_comm]; abel
  obtain ⟨x, e, large⟩ := d.large
  obtain ⟨u, h⟩ := Finset.dvd_sum (s := .univ) fun i _ => (dα i).mul_right (φ (c (x i)))
  replace h : τ * φ (∑ i, d.α i * c (x i)) = ∑ i, α i * φ.comp c (x i) + y * u := by simp [← h, sub_mul, Finset.mul_sum, mul_assoc]
  have := congr(‖$h‖).trans_le (norm_add_le ..)
  rw [rank_unit_mul unit, norm_hom] at this
  exact ⟨x, e, by linarith [rank_mul_le_left y u, norm_nonneg y]⟩

end FormsAsCovers.Hall
