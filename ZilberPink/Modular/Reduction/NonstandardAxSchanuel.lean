import Mathlib
import ZilberPink.Modular.Reduction.Statement
import ZilberPink.Modular.AxSchanuel.Statement
import ZilberPink.ModularCurves.JInvariant.Statements

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ZilberPinkModular.Z.AnalyticArcRankLemmas

open ZilberPinkModularCurves (ModRel IsCMValue Qb)

noncomputable section

open Filter Topology

theorem jC_eq_modularCurves_jC {w : ℂ} (hw : 0 < w.im) : ZilberPinkModular.modularJComplex w = ZilberPinkModularCurves.modularJComplex₂ w := by
  unfold ZilberPinkModular.modularJComplex ZilberPinkModularCurves.modularJComplex₂
  rw [dif_pos hw, UpperHalfPlane.ofComplex_apply_of_im_pos hw]

theorem analyticAt_jInvariant_of_im_pos (hJ1 : ZilberPinkModularCurves.P.J1) {w : ℂ} (hw : 0 < w.im) : AnalyticAt ℂ ZilberPinkModular.modularJComplex w := by
  have hopen : IsOpen ZilberPinkModularCurves.UpperHalfPlaneSet₅ := by
    show IsOpen {u : ℂ | 0 < u.im}
    exact isOpen_lt continuous_const Complex.continuous_im
  have hmem : ZilberPinkModularCurves.UpperHalfPlaneSet₅ ∈ 𝓝 w := hopen.mem_nhds hw
  have h1 : AnalyticAt ℂ ZilberPinkModularCurves.modularJComplex₂ w := hJ1.1.1.analyticAt hmem
  refine h1.congr ?_
  filter_upwards [hmem] with u hu
  exact (jC_eq_modularCurves_jC hu).symm

theorem dep_of_rk_pair {C F : Type} [Field C] [Field F] [Algebra C F] (u v : F)
    (h : ZilberPinkModular.rk C {u, v} ≤ 1) :
    ∃ H : MvPolynomial (Fin 2) C, H ≠ 0 ∧ MvPolynomial.aeval ![u, v] H = 0 := by
  by_cases huv : u = v
  · subst huv
    refine ⟨MvPolynomial.X 0 - MvPolynomial.X 1, ?_, by simp⟩
    intro h0
    have h1 := congrArg (MvPolynomial.eval (![1, 0] : Fin 2 → C)) h0
    simp at h1
  · by_contra hne
    have hind : AlgebraicIndependent C ![u, v] := by
      rw [algebraicIndependent_iff]
      intro p hp
      by_contra hp0
      exact hne ⟨p, hp0, hp⟩
    have hr : Set.range ![u, v] = {u, v} := by
      ext z
      constructor
      · rintro ⟨i, rfl⟩
        fin_cases i <;> simp
      · rintro (rfl | rfl)
        · exact ⟨0, rfl⟩
        · exact ⟨1, rfl⟩
    have hI : (AlgebraicIndependent.matroid C F).Indep {u, v} := by
      rw [AlgebraicIndependent.matroid_indep_iff]
      exact hind.to_subtype_range' hr
    have h1 := hI.encard_le_eRk_of_subset subset_rfl
    rw [Set.encard_pair huv] at h1
    have h2 : (2 : ℕ∞) ≤ 1 := h1.trans h
    exact absurd h2 (by norm_num)

theorem alg_tower_k0 (k0 : IntermediateField ℚ ℂ)
    (hQb : ((algebraicClosure ℚ ℂ : IntermediateField ℚ ℂ) : Set ℂ) ⊆ k0) (x y : ℂ)
    (h : IsAlgebraic (IntermediateField.adjoin Qb ({x} : Set ℂ)) y) :
    IsAlgebraic (IntermediateField.adjoin k0 ({x} : Set ℂ)) y := by
  have hle : ∀ u ∈ IntermediateField.adjoin Qb ({x} : Set ℂ),
      u ∈ IntermediateField.adjoin k0 ({x} : Set ℂ) := by
    intro u hu
    have e1 := IntermediateField.restrictScalars_adjoin (F := ℚ)
      (algebraicClosure ℚ ℂ : IntermediateField ℚ ℂ) ({x} : Set ℂ)
    have e2 := IntermediateField.restrictScalars_adjoin (F := ℚ) k0 ({x} : Set ℂ)
    have h1 : u ∈ IntermediateField.adjoin ℚ
        (((algebraicClosure ℚ ℂ : IntermediateField ℚ ℂ) : Set ℂ) ∪ {x}) := by
      rw [← e1]
      exact hu
    have h2 : u ∈ IntermediateField.adjoin ℚ ((k0 : Set ℂ) ∪ {x}) := by
      refine IntermediateField.adjoin.mono _ _ _ ?_ h1
      intro v hv
      rcases hv with hv | hv
      · left
        exact hQb hv
      · right
        exact hv
    rw [← e2] at h2
    exact h2
  let φ : IntermediateField.adjoin Qb ({x} : Set ℂ) →+* IntermediateField.adjoin k0 ({x} : Set ℂ) :=
    { toFun := fun u => ⟨u, hle u u.2⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  letI : Algebra (IntermediateField.adjoin Qb ({x} : Set ℂ))
      (IntermediateField.adjoin k0 ({x} : Set ℂ)) := φ.toAlgebra
  haveI : IsScalarTower (IntermediateField.adjoin Qb ({x} : Set ℂ))
      (IntermediateField.adjoin k0 ({x} : Set ℂ)) ℂ :=
    IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  exact h.tower_top (IntermediateField.adjoin k0 ({x} : Set ℂ))

theorem exists_reps {n : ℕ} (U : Finset (Fin n)) (Rl : Fin n → Fin n → Prop)
    (hsymm : ∀ i k, Rl i k → Rl k i) (hrefl : ∀ i, Rl i i) :
    ∃ T1 : Finset (Fin n), T1 ⊆ U ∧ (∀ i ∈ T1, ∀ k ∈ T1, i ≠ k → ¬ Rl i k) ∧
      ∀ i ∈ U, ∃ k ∈ T1, Rl i k := by
  classical
  let P : Finset (Finset (Fin n)) :=
    U.powerset.filter (fun A => ∀ i ∈ A, ∀ k ∈ A, i ≠ k → ¬ Rl i k)
  have hP : P.Nonempty := ⟨∅, by simp [P]⟩
  obtain ⟨T1, hT1P, hmax⟩ := Finset.exists_max_image P Finset.card hP
  simp only [P, Finset.mem_filter, Finset.mem_powerset] at hT1P
  refine ⟨T1, hT1P.1, hT1P.2, fun i hi => ?_⟩
  by_cases hiT : i ∈ T1
  · exact ⟨i, hiT, hrefl i⟩
  by_contra hno
  push_neg at hno
  have hins : insert i T1 ∈ P := by
    simp only [P, Finset.mem_filter, Finset.mem_powerset]
    refine ⟨Finset.insert_subset hi hT1P.1, fun x hx y hy hxy => ?_⟩
    rw [Finset.mem_insert] at hx hy
    rcases hx with rfl | hx <;> rcases hy with rfl | hy
    · exact absurd rfl hxy
    · exact hno y hy
    · exact fun h => hno x hx (hsymm _ _ h)
    · exact hT1P.2 x hx y hy hxy
  have h1 := hmax _ hins
  rw [Finset.card_insert_of_notMem hiT] at h1
  omega


end

end ZilberPinkModular.Z.AnalyticArcRankLemmas
