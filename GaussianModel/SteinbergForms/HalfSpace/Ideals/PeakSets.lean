import GaussianModel.SteinbergForms.HalfSpace.CanonicalWeight

noncomputable section
namespace SteinbergForms.Lam
open SteinbergRankThree.Half SteinbergForms.Hs
open scoped NNReal MatrixGroups Topology
open Function Set Filter

variable [SteinbergRankThree.Datum] {m : ℕ} {y z : Hs m} {γ δ : GL (Fin (m + 1)) ℚ_[ℓ]}

def crest (γ : GL (Fin (m + 1)) ℚ_[ℓ]) : Set (Hs m) := {z | ‖peak (γ • z)‖₊ = canon (γ • z) ^ peakDeg m}

theorem mem_crest : z ∈ crest γ ↔ ‖slash (peakDeg m) γ peak z‖₊ = canon z ^ peakDeg m := by
  rw [nnnorm_slash, mul_eq_right₀ (pow_pos (canon_pos _) _).ne', div_eq_one_iff_eq (pow_pos (canon_pos _) _).ne']; rfl

theorem exists_crest (z : Hs m) : ∃ γ, z ∈ crest γ := have ⟨γ, h⟩ := exists_smul_mem_chamber z; ⟨γ.toGL, nnnorm_peak h⟩

theorem height_crest (h : z ∈ crest γ) : height (γ • z) ≤ ℓ := by
  obtain ⟨c, p, k⟩ := peak_decay (m := m)
  by_contra! l
  exact ((Eq.ge h).trans (k _)).not_gt (mul_lt_of_lt_one_right (pow_pos (canon_pos _) _)
    (NNReal.rpow_lt_one (inf_le_right.trans_lt ((div_lt_one (height_pos _)).2 l)) p))

theorem spread_crest (h : y ∈ crest γ) (k : z ∈ crest γ) : spread y z ≤ ℓ ^ 4 := by
  grw [← spread_smul γ, spread_le_height, height_crest h, height_crest k]; exact le_of_eq (by ring)

theorem finite_crests (R) : (range fun γ => crest γ ∩ region (Hs m) R).Finite := by
  have l := ell_pos
  refine (((finite_peaks (m := m) R (ε := (((ℓ : ℝ≥0) ^ R) ^ (m + 1))⁻¹ ^ peakDeg m) (by positivity)).image
    fun f => {z | ∃ M, f ⟨z, M⟩ = canon z ^ peakDeg m}).insert ∅).subset (range_subset_iff.2 fun γ => (eq_empty_or_nonempty _).imp id fun ⟨z, a, b⟩ => ?_)
  refine ⟨_, ⟨γ, ⟨z, b, ?_⟩, rfl⟩, by ext; simp [mem_crest, and_comm]⟩
  rw [mem_crest.1 a]; gcongr
  exact inv_le_of_inv_le₀ (canon_pos z) (by grw [inv_canon_le, mem_region_iff_height.1 b])

theorem exists_crests (R) : ∃ T : Finset (GL (Fin (m + 1)) ℚ_[ℓ]), ∀ z ∈ region (Hs m) R, ∃ γ ∈ T, z ∈ crest γ := by
  obtain ⟨T, -, f, e⟩ := (finite_crests (m := m) R).exists_subset_finite_image_eq image_univ.ge
  refine ⟨f.toFinset, fun z M => ?_⟩
  obtain ⟨γ, h⟩ := exists_crest z
  obtain ⟨δ, a, b⟩ := e.ge (mem_range_self γ)
  exact ⟨δ, f.mem_toFinset.2 a, (b.ge ⟨h, M⟩).1⟩

theorem exists_unit (γ : GL (Fin (m + 1)) ℚ_[ℓ]) : ∃ j : Hs m → Cl, (∀ 𝕜, IsFn 𝕜 j ∧ IsInv 𝕜 j) ∧ (∀ z, j z ≠ 0) ∧ ∀ z, canon z = ‖j z‖₊ * canon (γ • z) := by
  have d := γ.det_ne_zero
  refine ⟨fun z => algebraMap _ Cl γ.1.det / z.factor γ ^ (m + 1), fun 𝕜 => ⟨by is_fn, by is_fn⟩, by simp [d], fun z => ?_⟩
  have := nnnorm_ne_zero_iff.2 d
  have := nnnorm_ne_zero_iff.2 (z.factor_ne_zero γ)
  simp only [canon_smul, nnnorm_div, nnnorm_pow, nnnorm_algebraMap']; field_simp

end SteinbergForms.Lam
