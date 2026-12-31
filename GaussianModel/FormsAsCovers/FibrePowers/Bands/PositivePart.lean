import GaussianModel.FormsAsCovers.FibrePowers.Bands.Dense
noncomputable section
namespace FormsAsCovers.Powers.Bands
open GaussianFoundations Rules Filter Topology MeasureTheory Real
variable {L : Lin} [World L] {Z : GaussianFoundations.Flow} {C : Square L Z} [C.Wide] {S : Zeros.Spectrum Z} {A : Z → ℝ} {ε : ℝ}

theorem IsTheta.tsum {ι : Type} {f : ι → Z → ℝ} {u : ι → ℝ} (h : ∀ k, IsTheta C (f k)) (s : Summable u) (b : ∀ c, |c| ≤ 1 → ∀ k, Bound c (u k) (f k)) :
    (∀ z, Summable (f · z)) ∧ IsTheta C fun z => ∑' k, f k z := by
  have l (k z) : ‖f k z‖ ≤ u k := by simpa using b (1 / 2) (by norm_num) k z
  have sum (z) := s.of_norm_bounded (l · z)
  have c := continuous_tsum (fun k => (h k).continuous) s l
  have part (t : Finset ι) : IsTheta C (∑ k ∈ t, f k) := Finset.sum_induction _ _ (fun _ _ => .add) .zero fun k _ => h k
  have tail (t : Finset ι) (c) (m : |c| ≤ 1) : Bound c (∑' k : {k // k ∉ t}, u k) ((fun z => ∑' k, f k z) - ∑ k ∈ t, f k) := fun z => by
    rw [Pi.sub_apply, Finset.sum_apply, ← (sum z).sum_add_tsum_subtype_compl t, add_sub_cancel_left]
    exact tsum_of_norm_bounded (E := ℝ) ((s.subtype _).hasSum.mul_right _) fun k => b c m k z
  obtain ⟨K, k⟩ := exists_size_le Z
  have near (t) := k (c.sub (part t).continuous) (tail t 1 (by simp)) (tail t (-1) (by simp))
  refine ⟨sum, fun z => tsum_nonneg fun k => (h k).nonneg z, c, by simpa using (near ∅).1, fun ε p => ?_⟩
  obtain ⟨t, small⟩ := (((tendsto_tsum_compl_atTop_zero u).mul_const K).eventually_le_const (u := ε / 2) (by simpa)).exists
  obtain ⟨ψ, fin, e, d⟩ := (part t).near _ (half_pos p)
  have := size_add_le (near t).1 ((part t).integrable.sub (integrable_open fin.isOpen))
  rw [sub_add_sub_cancel] at this
  exact ⟨ψ, fin, by linarith, by linarith [(near t).2]⟩

end FormsAsCovers.Powers.Bands
