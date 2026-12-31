import ForMathlib.Complements
import ForMathlib.Operators.QuantumControl.VonNeumann

open Set Filter Topology NormedSpace

namespace Science.MatrixGroups

open QuantumControl

section Algebra

variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [FiniteDimensional ℝ A]

private theorem hasStrictFDerivAt_prod_exp {ι : Type*} [Fintype ι] (a : ι → A) (L : List ι) :
    HasStrictFDerivAt (fun t : ι → ℝ => (L.map fun i => exp (t i • a i)).prod)
      ((L.map fun i => (ContinuousLinearMap.proj i : (ι → ℝ) →L[ℝ] ℝ).smulRight (a i)).sum) 0 := by
  have := FiniteDimensional.complete ℝ A
  induction L with
  | nil => simpa using hasStrictFDerivAt_const (𝕜 := ℝ) (1 : A) (0 : ι → ℝ)
  | cons i L ih =>
    have h1 : HasStrictFDerivAt (fun t : ι → ℝ => exp (t i • a i))
        ((ContinuousLinearMap.proj i : (ι → ℝ) →L[ℝ] ℝ).smulRight (a i)) 0 := by
      have h0 : HasStrictFDerivAt (exp : A → A) (1 : A →L[ℝ] A)
          (((ContinuousLinearMap.proj i : (ι → ℝ) →L[ℝ] ℝ).smulRight (a i)) 0) := by
        simpa using hasStrictFDerivAt_exp_zero (𝕂 := ℝ) (𝔸 := A)
      exact h0.comp 0 ((ContinuousLinearMap.proj i : (ι → ℝ) →L[ℝ] ℝ).smulRight (a i)).hasStrictFDerivAt
    have h2 := h1.mul' ih
    simp only [List.map_cons, List.prod_cons, List.sum_cons]
    refine h2.congr_fderiv ?_
    simp [add_comm]

theorem eventually_mem_of_span {G H : Submonoid A} (hHG : H ≤ G)
    (closed : ∀ x ∈ closure (G : Set A), IsUnit x → x ∈ G) (inv : ∀ g ∈ G, Ring.inverse g ∈ G)
    {S : Set A} (hS : S ⊆ lieAlgebraOf H) (hspan : lieAlgebraOf G ⊆ Submodule.span ℝ S) :
    ∀ᶠ g in 𝓝 (1 : A), g ∈ G → g ∈ H := by
  classical
  have := FiniteDimensional.complete ℝ A
  let _ : NormedAlgebra ℚ A := .restrictScalars ℚ ℝ A
  obtain ⟨T, hTS, hT, hind⟩ := exists_linearIndependent ℝ S
  have hfin : T.Finite := hind.setFinite
  have := hfin.fintype
  obtain ⟨D, hD⟩ := (Submodule.span ℝ S).exists_isCompl
  have := FiniteDimensional.complete ℝ D
  have small := eventually_eq_zero closed inv (D := D) fun Y hY hY' =>
    (Submodule.disjoint_def.1 hD.disjoint) Y (hspan hY') hY
  set L := (Finset.univ : Finset T).toList
  have h1 := (hasStrictFDerivAt_prod_exp (fun i : T => (i : A)) L).comp (0 : (T → ℝ) × D)
    (ContinuousLinearMap.fst ℝ (T → ℝ) D).hasStrictFDerivAt
  have h2 : HasStrictFDerivAt (fun p : (T → ℝ) × D => exp (p.2 : A))
      (D.subtypeL.comp (ContinuousLinearMap.snd ℝ (T → ℝ) D)) 0 := by
    have h0 : HasStrictFDerivAt (exp : A → A) (1 : A →L[ℝ] A)
        ((D.subtypeL.comp (ContinuousLinearMap.snd ℝ (T → ℝ) D)) 0) := by
      simpa using hasStrictFDerivAt_exp_zero (𝕂 := ℝ) (𝔸 := A)
    exact h0.comp 0 (D.subtypeL.comp (ContinuousLinearMap.snd ℝ (T → ℝ) D)).hasStrictFDerivAt
  have h3 := (h1.mul' h2).map_nhds_eq_of_surj (by
    rw [eq_top_iff, ← hD.sup_eq_top, ← hT, sup_le_iff, Submodule.span_le]
    refine ⟨fun x hx => ⟨(Pi.single ⟨x, hx⟩ 1, 0), ?_⟩, fun y hy => ⟨(0, ⟨y, hy⟩), ?_⟩⟩
    · simp [L, Pi.single_apply]
    · simp [L])
  have h4 : ∀ᶠ p : (T → ℝ) × D in 𝓝 0, exp (p.2 : A) ∈ G → p.2 = 0 :=
    (continuous_snd.tendsto' (0 : (T → ℝ) × D) 0 rfl).eventually small
  have h5 := image_mem_map (m := fun p : (T → ℝ) × D =>
    (L.map fun i : T => exp (p.1 i • (i : A))).prod * exp (p.2 : A)) h4
  have h6 : map (fun p : (T → ℝ) × D =>
      (L.map fun i : T => exp (p.1 i • (i : A))).prod * exp (p.2 : A)) (𝓝 0) = 𝓝 1 :=
    h3.trans (by simp)
  rw [h6] at h5
  filter_upwards [h5]
  rintro _ ⟨p, hp, rfl⟩ hg
  have hH : (L.map fun i : T => exp (p.1 i • (i : A))).prod ∈ H :=
    H.list_prod_mem fun x hx => by
      obtain ⟨i, -, rfl⟩ := List.mem_map.1 hx
      exact hS (hTS i.2) _
  have hU : IsUnit (L.map fun i : T => exp (p.1 i • (i : A))).prod :=
    List.prod_isUnit fun x hx => by
      obtain ⟨i, -, rfl⟩ := List.mem_map.1 hx
      exact isUnit_exp _
  have := G.mul_mem (inv _ (hHG hH)) hg
  rw [Ring.inverse_mul_cancel_left _ _ hU] at this
  simpa [hp this] using hH

end Algebra

end Science.MatrixGroups
