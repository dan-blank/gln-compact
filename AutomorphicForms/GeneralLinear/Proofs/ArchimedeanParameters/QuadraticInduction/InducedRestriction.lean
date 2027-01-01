import AutomorphicForms.GeneralLinear.Proofs.ArchimedeanParameters.BaseChange.IsobaricConcatenation

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate BoundedContinuousFunction ContDiff ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.QuadraticInductionTheorem
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.WhittakerExponentBound GeneralLinearForms.ArchimedeanParameters

theorem ev_hom {ι : Type} [Fintype ι] (ψ : (ι → ℝ) →+* ℝ) : ∃ j, ∀ x, ψ x = x j := by
  have h1 : ∑ j, ψ (Pi.single j 1) = 1 := by
    rw [← map_sum]
    have : ∑ j, Pi.single (M := fun _ : ι => ℝ) j 1 = 1 := Finset.univ_sum_single (1 : ι → ℝ)
    rw [this, map_one]
  obtain ⟨j, hj⟩ : ∃ j, ψ (Pi.single j 1) ≠ 0 := by
    by_contra h
    push Not at h
    simp [h] at h1
  have hid : ψ (Pi.single j 1) * ψ (Pi.single j 1) = ψ (Pi.single j 1) := by
    rw [← map_mul, ← Pi.single_mul, one_mul]
  have he : ψ (Pi.single j 1) = 1 := by
    have := mul_right_cancel₀ hj (hid.trans (one_mul _).symm)
    exact this
  let ρ : ℝ →+* ℝ :=
    { toFun := fun t => ψ (Pi.single j t)
      map_one' := he
      map_mul' := fun a b => by rw [← map_mul, ← Pi.single_mul]
      map_zero' := by rw [Pi.single_zero, map_zero]
      map_add' := fun a b => by rw [← map_add, ← Pi.single_add] }
  have hρ : ρ = RingHom.id ℝ := Subsingleton.elim _ _
  refine ⟨j, fun x => ?_⟩
  have h2 : x * Pi.single j 1 = Pi.single j (x j) := by
    funext i
    by_cases hi : i = j
    · subst hi; simp
    · simp [Pi.single_eq_of_ne hi]
  calc ψ x = ψ x * ψ (Pi.single j 1) := by rw [he, mul_one]
    _ = ρ (x j) := by rw [← map_mul, h2]; rfl
    _ = x j := by rw [hρ]; rfl

theorem rA_complex (x : CharacterEntry) : rA ℂ x = x.2 + (x.1 : ℂ) / 2 := by
  simp [rA, dd, Complex.finrank_real_complex]; norm_num
theorem rB_complex (x : CharacterEntry) : rB ℂ x = x.2 - (x.1 : ℂ) / 2 := by
  simp [rB, dd, Complex.finrank_real_complex]; norm_num

theorem ms {ι κ : Type} [Fintype ι] [Fintype κ] (s : ι → ℝ) (x : κ → CharacterEntry)
    (h : ∑ τ, (({I * (s τ : ℂ)} : Multiset ℂ) + {I * (s τ : ℂ)}) = ∑ w, (({rA ℂ (x w)} : Multiset ℂ) + {rB ℂ (x w)})) :
    (∀ w, (x w).1 = 0) ∧ ∑ τ, ({I * (s τ : ℂ)} : Multiset ℂ) = ∑ w, {(x w).2} := by
  have key : ∀ c, c ∈ ∑ w, (({rA ℂ (x w)} : Multiset ℂ) + {rB ℂ (x w)}) → c.re = 0 := by
    intro c hc
    rw [← h, Multiset.mem_sum] at hc
    obtain ⟨τ, -, hτ⟩ := hc
    have : c = I * (s τ : ℂ) := by simpa using hτ
    rw [this]; simp
  have h0 : ∀ w, (x w).1 = 0 := by
    intro w
    have ha := key (rA ℂ (x w)) (Multiset.mem_sum.2 ⟨w, Finset.mem_univ _, by simp⟩)
    have hb := key (rB ℂ (x w)) (Multiset.mem_sum.2 ⟨w, Finset.mem_univ _, by simp⟩)
    rw [rA_complex] at ha
    rw [rB_complex] at hb
    have h3 : (((x w).1 : ℂ) / 2).re = ((x w).1 : ℝ) / 2 := by
      rw [show ((x w).1 : ℂ) / 2 = (((x w).1 : ℝ) / 2 : ℝ) by push_cast; rfl, ofReal_re]
    rw [add_re, h3] at ha
    rw [sub_re, h3] at hb
    have : ((x w).1 : ℝ) = 0 := by linarith
    exact_mod_cast this
  refine ⟨h0, ?_⟩
  have h4 : ∀ w, (({rA ℂ (x w)} : Multiset ℂ) + {rB ℂ (x w)}) = {(x w).2} + {(x w).2} := by
    intro w; rw [rA_complex, rB_complex, h0 w]; simp
  simp_rw [h4] at h
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib] at h
  ext c
  have := congrArg (Multiset.count c) h
  rw [Multiset.count_add, Multiset.count_add] at this
  omega

end GeneralLinearForms.Proofs₂.QuadraticInductionTheorem
