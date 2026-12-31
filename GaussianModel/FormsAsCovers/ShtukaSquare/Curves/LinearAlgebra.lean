import GaussianModel.FormsAsCovers.ShtukaSquare.Curves.Jets
noncomputable section
namespace FormsAsCovers.Blur.Curves
open Grand GaussianFoundations GaussianFoundations.Laurent GaussianFoundations.Galois QuaternionForms Set Filter Topology MeasureTheory
open Maass (Profile)
open scoped BigOperators
variable {E : Type} [VField E] {η δ ε r : ℝ} [P : Fact (0 < η)] {a b c m Λ : E} {N Z : (lin E).Sub Unit}

theorem size_frobenius (ia : 0 ≤ v a) (ib : 0 ≤ v b) (d : b ∣ᵥ c) : size η (a * b) + size η c ≤ size η b + size η (a * c) := le_of_forall_pos_le_add fun ε p => by
  obtain ⟨c, ic, rfl⟩ := d
  obtain ⟨k, y, s, t, ik, iy, is, it, e, l⟩ := exists_ore η ib (v_mul_nonneg ib ic) p
  have one := size_le_of_congr e ia
  rw [← mul_assoc, ← mul_assoc a _ y] at one
  rw [mul_assoc, ← mul_add] at l
  linarith [le_size_mul (η := η) (v_mul_nonneg ia ib) ik, size_mul_le_left (η := η) iy (a * (b * c)), size_mul_le_left (η := η) (int_add is (v_mul_nonneg ic it)) b]

variable {n : ℕ} [NeZero n] {α : Profile (FarGroup n)} {W : ℝ} {k : ℕ} {J : Jets E α W}

variable (η δ J) in
def Jets.Invertible (a : Fin k → V n) : Prop := ∃ (p c : Fin k → E) (I : E), (∀ i, ProjAlong (J.K (a i)) (p i) ∧ 0 ≤ v (c i)) ∧ IsLattice J.N I ∧
  (1 - δ) * rk J.N ≤ size η ((∑ i, c i * p i) * I)

theorem Jets.Invertible.le {a : Fin k → V n} (h : J.Invertible η δ a) (o : On J.frame.sitesᶜ Z) (l : IsLattice (J.N ⊓ Z) Λ) :
    size η Λ ≤ ∑ i, length η (J.K (a i)) Λ + δ * (rk J.N * rk Z) := by
  obtain ⟨p, c, I, h, lat, big⟩ := h
  obtain ⟨z, hz, rfl, oz⟩ := exists_proj J.frame.countable o
  obtain ⟨e, ie, ee, re⟩ := exists_int_idem J.N
  obtain ⟨g, fix, new⟩ := Apart.exists_copy ⟨_, lies_prod.2 ⟨on_iff_lies.1 J.on_N, J.lies_K⟩, oz⟩ (e, ∑ i, c i * p i)
  have sum : size η (g • (∑ i, c i * p i) * Λ) ≤ ∑ i, length η (J.K (a i)) Λ := by
    rw [Finset.smul_sum, Finset.sum_mul]
    refine (Finset.le_sum_of_subadditive _ size_zero.le size_add_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [← show g • J.K (a i) = J.K (a i) from congrArg (·.2 (a i)) fix, length_eq ((h i).1.smul g), smul_mul', mul_assoc]
    exact size_mul_le_right (int_smul g (h i).2) _
  have im : 0 ≤ v (g • ∑ i, c i * p i) := int_smul g (le_v_sum fun i _ => v_mul_nonneg (h i).2 (h i).1.int)
  generalize ∑ i, c i * p i = m at *
  obtain ⟨oe, om⟩ : g • e ⫫ z ∧ g • m ⫫ z := prod_apart.1 new
  have he : IsProj (g • e) := ⟨int_smul g ie, by rw [← smul_mul', ee]⟩
  have both := hz.mul he oe.symm
  have key := size_frobenius (η := η) im both.int ⟨Λ, l.int, ((ran_le_idem (a := Λ) both.idem).1 (by
    rw [ran_mul oe.symm, ← smul_ran, re, show g • J.N = J.N from congrArg (·.1) fix, inf_comm]; exact l.le)).symm⟩
  rw [om.commute.left_comm, hz.size_mul (by apart), hz.size_mul oe.symm, ← smul_mul', size_smul, size_smul, IsProj.size ⟨ie, ee⟩, ← rk_ran e, re] at key
  grw [← show e * I = I from (ran_le_idem ee).1 (lat.le.trans re.ge), ← mul_assoc, size_mul_le_left lat.int] at big
  rw [rk_ran]; linear_combination key + sum + ‖z‖ * big

theorem Jets.sound {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {ν} {a : Fin k → Ω → V n} {d : Ω → ℝ} (law : ∀ i, MeasurePreserving (a i) μ ν)
    (total : k * α.mass ≤ W) (h : ∀ᵐ x ∂μ, J.Invertible η (d x) (a · x)) (int : Integrable d μ) (mean : ∫ x, d x ∂μ ≤ δ) : J.Sound η δ ν := fun Z Λ o l => by
  have c := J.continuous_share (η := η) Λ
  have i (i) : Integrable (fun x => J.share η Λ (a i x)) μ := .of_bound (c.measurable.comp (law i).measurable).aestronglyMeasurable (rk Z)
    (.of_forall fun _ => (abs_of_nonneg (J.share_nonneg ..)).trans_le (J.share_le o l.le _))
  have j := (integrable_finsetSum .univ fun k _ => i k).mul_const J.unit
  have key := integral_mono_ae (integrable_const (size η Λ)) (j.add (int.mul_const (rk J.N * rk Z))) <| h.mono fun x h => by
    simpa [Jets.share, ← Finset.sum_div, J.unit_pos.ne'] using h.le o l
  have e (i) : ∫ x, J.share η Λ (a i x) ∂μ = ∫ a, J.share η Λ a ∂ν := by rw [← (law i).map_eq, integral_map (law i).aemeasurable c.aestronglyMeasurable]
  simp only [integral_add' j (int.mul_const _), integral_mul_const, integral_finsetSum _ fun k _ => i k, e, integral_const, probReal_univ, one_smul, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at key
  have pos : 0 ≤ ∫ a, J.share η Λ a ∂ν := integral_nonneg (J.share_nonneg Λ)
  have := J.frame.unit_pos; have := J.N_pos; have := rk_nonneg Z
  rw [sub_le_iff_le_add, div_le_iff₀ J.N_pos, ← size]; rw [Jets.unit] at key
  linear_combination key + rk J.N * rk Z * mean + (∫ a, J.share η Λ a ∂ν) * (J.frame.unit * total - J.rk_N)

end FormsAsCovers.Blur.Curves
