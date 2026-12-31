import AnabelianGeometry.TeichmullerForms.Siegel.Galois.Moduli

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.Siegel
open Matrix Filter Topology Galois

variable {p : ℕ} [Fact p.Prime] {n : Type} [Fintype n] [DecidableEq n]
  {ψ : ℚ_[p] → ℂ} {ϑ : (n ⊕ n → ℚ_[p]) → ℂ}

theorem IsThetaNull.exists_finset_similitude (h : IsThetaNull ψ ϑ) (N : ℕ) :
    ∃ S : Finset ℂ, ↑S ⊆ Set.range ϑ ∪ Set.range ψ ∧ ∀ σ : ℂ ≃+* ℂ, (∀ x ∈ S, σ x = x) →
      ∃ (ν : ℤ_[p]ˣ) (ρ : Matrix (n ⊕ n) (n ⊕ n) ℤ_[p]), IsSimilitude ν ρ ∧
        (∀ i j, (p : ℤ_[p]) ^ N ∣ (ρ - 1) i j) ∧ (∀ t, σ (ψ t) = ψ ((ν : ℤ_[p]) * t)) ∧
        ∀ y, σ (ϑ y) = ϑ (act ρ y) := by
  classical
  obtain ⟨τ, w, H⟩ := h
  obtain ⟨ν, hw, hψ⟩ := H.marking
  have hp := NeZero.pos p
  by_cases h0 : ϑ = 0
  · refine ⟨{e (1 / (p ^ N : ℕ))}, ?_, fun σ hσ => ⟨_, _, isSimilitude_diagonal _, ?_, map_character H σ, by simp [h0]⟩⟩
    · rw [Finset.coe_singleton, Set.singleton_subset_iff]
      refine .inr ⟨((ν⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) * ((1 / p ^ N : ℚ) : ℚ_[p]), ?_⟩
      rw [hψ, ← mul_assoc, ← PadicInt.coe_mul, ν.mul_inv, PadicInt.coe_one, one_mul,
        stdChar_ratCast ⟨N, 1, by simp [hp.ne']⟩]
      simp
    · have : (p : ℤ_[p]) ^ N ∣ padicCyclotomic p σ - 1 := by
        simpa [padicCyclotomic] using
          map_dvd (toPadic p) ((cyclotomic_spec (σ := σ) (pow_pos hp N) (k := 1)).1 (by simpa using hσ))
      rintro (i | i) (j | j) <;> by_cases hij : i = j <;> simp [hij, this]
  obtain ⟨y₀, hy₀⟩ := Function.ne_iff.1 h0
  obtain ⟨M, -, hM⟩ := (hasBasis_congr 1).eventually_iff.1
    (((isLocallyConstant_of_hasPeriod H).comp_continuous (continuous_act_left y₀)).eventually_eq 1)
  obtain ⟨T, hT, hmod, hfix⟩ := exists_moduli H.mem (q := p ^ N * p ^ M) (by positivity)
  have hX : (Set.range ϑ ∪ Set.range ψ).Countable := (countable_range_of_hasPeriod H).union
    ((Algebraic.countable ℚ ℂ).mono (Set.range_subset_iff.2 (isAlgebraic_character H)))
  obtain ⟨S, hS, agree⟩ := exists_finset_agree hX hT fun t ht =>
    (hmod t ht).isAlgebraic H h0 (countable_closure hX) fun y => Subfield.subset_closure (.inl ⟨y, rfl⟩)
  refine ⟨insert (ϑ y₀) S, by simp [Set.insert_subset_iff, hS], fun σ hσ => ?_⟩
  rw [Finset.forall_mem_insert] at hσ
  obtain ⟨α, hα, hαT⟩ := agree σ hσ.2
  obtain ⟨u, hu, hu₁⟩ := hfix α hαT
  obtain ⟨c, hc⟩ := hu.act_eq H h0
  have hs := (hw.inv.mul (hu.isSimilitude p)).mul hw
  have hρ := hu₁.conj hw.isUnit
  generalize w⁻¹ * u.map (toPadic p) * w = ρ at hc hs hρ
  simp only [fun y => hα _ (.inl ⟨y, rfl⟩)] at hc
  have h₁ : ϑ (act ρ y₀) = ϑ y₀ := (hM (hρ.of_dvd (dvd_mul_left ..))).trans (by simp [act_identity])
  obtain rfl : c = 1 := (right_eq_mul₀ hy₀).1 (by simpa only [hσ.1, h₁] using hc y₀)
  exact ⟨padicCyclotomic p α, ρ, by simpa using hs, fun i j => by simpa using hρ.of_dvd (dvd_mul_right ..) i j,
    fun t => by rw [← hα _ (.inr ⟨t, rfl⟩), map_character H], by simpa using hc⟩

theorem IsThetaNull.eq_one_of_act (h : IsThetaNull ψ ϑ) (h0 : ϑ ≠ 0) {ρ : Matrix (n ⊕ n) (n ⊕ n) ℤ_[p]}
    (hρ : ∀ i j, (p : ℤ_[p]) ^ 2 ∣ (ρ - 1) i j) {c : ℂ} (hc : ∀ y, ϑ (act ρ y) = c * ϑ y) : ρ = 1 :=
  eq_of_act h h0 (.refl 1) (fun i j => by simpa using hρ i j) (c := c) fun y => (hc y).trans (by simp [act_identity])

end MainClauses.AnabelianReciprocity.Forms.Siegel
