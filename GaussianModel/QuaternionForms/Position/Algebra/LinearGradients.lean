import GaussianModel.QuaternionForms.Position.Charts

noncomputable section
namespace QuaternionForms.Position
open Set Function Filter Topology MeasureTheory Walls Quaternion
open scoped ENNReal

theorem mem_of_functionals {M : Submodule ℝ ℍ} {q : ℍ} (h : ∀ Λ : ℍ →L[ℝ] ℝ, (∀ c ∈ M, Λ c = 0) → Λ q = 0) : q ∈ M :=
  M.orthogonal_orthogonal ▸ fun w m => h (innerSL ℝ w) ((M.mem_orthogonal' w).1 m)

section
variable {D C X : Type} [TopologicalSpace C] [MeasurableSpace C] [Layered C] [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X] [T2Space X]
  [SigmaCompactSpace X] {H : Set (X → ℝ≥0∞)} [Boxed H] {V : Set X} {Y : Cut H V} {G : Y.Gradient} {π : X → C} {φ f g : C → ℝ} {u w : C → ℍ} {K : Set ℝ}

theorem Covers.testOn (c : Covers G π) (a : Continuous φ) (k : IsCompact K) (s : Supp K φ) : TestOn (V.indicator fun x => φ (π x)) V := by
  have t : tsupport (V.indicator fun x => φ (π x)) ⊆ shell V π K :=
    closure_minimal (fun x n => (indicator_apply_ne_zero.1 n).imp_right fun n => by_contra fun z => n (s _ z)) (c.isCompact k).isClosed
  exact ⟨.of_continuous (continuous_of_tsupport fun x n => ((a.comp_continuousOn c.continuousOn).congr eqOn_indicator).continuousAt
    (Y.isRegion.isOpen.mem_nhds (t n).1)) ((c.isCompact k).of_isClosed_subset isClosed_closure t), fun _ n => (t n).1⟩

theorem Covers.form (c : Covers G π) (a : Continuous φ) (k : IsCompact K) (s : Supp K φ) (p : Has G π f u) (q : Has G π g w) :
    Integrable (fun a => φ a • Real.exp (-level a) • (star (u a) * w a)) (vol C) ∧
      Y.Ω (V.indicator fun x => φ (π x)) (fun x => f (π x)) (fun x => g (π x)) = ∫ a, φ a • Real.exp (-level a) • (star (u a) * w a) ∂vol C := by
  have i : Integrable (fun a => φ a • Real.exp (-level a) • (star (u a) * w a)) (vol C) := by
    have := p.2; have := q.2; exact Continuous.integrable_of_hasCompactSupport (by fun_prop) (s.compact k).smul_right
  have t := c.testOn a k s
  rw [G.Ω_eq t (fun x n => p.smooth x (t.subset n)) fun x n => q.smooth x (t.subset n), ← c.integral i.1]
  refine ⟨i, integral_congr_ae ?_⟩
  filter_upwards [G.ae_mem, p.eq, q.eq] with x m p q
  simp only [indicator_of_mem m, p, q, herm_op_smul, op_smul_herm, herm_self_smul, mul_smul_comm, smul_mul_assoc, mul_one, Real.exp_neg]
  match_scalars; field_simp

theorem Has.mem [SecondCountableTopology C] (h : Has G π f u) (c : Covers G π) (s : ∀ i, Sm H V π fun a => part i (u a)) {M : Submodule ℝ ℍ} (m : ∀ φ f g, Y.Ω φ f g ∈ M) (a) : u a ∈ M := by
  refine mem_of_functionals fun Λ z => c.eq_zero (φ := fun a => Λ (u a)) ?_ univ_mem fun φ K p k t _ => ?_
  · have s (i) := (s i).mul (.const (Λ (unit i)))
    convert (((s 0).add (s 1)).add (s 2)).add (s 3) with a
    simpa [Fin.sum_univ_four] using congrArg Λ (sum_part (u a)).symm
  obtain ⟨i, e⟩ := c.form p.1 k t (c.rad contDiff_id) h
  simpa using (Λ.integral_comp_comm i).trans (e ▸ z _ (m ..))

variable [Calculus C] [Group D] [TopologicalSpace D] [MeasurableSpace D] [Scaled D] [Cylinder D C] [Solves D C] {o o' : C} {ray : C → S3}

end

variable {F D B : Type} [VField F] [VComplete F] [Group D] [TopologicalSpace D] [MeasurableSpace D] [Scaled D] [NRing B] [HasConst B]
  {c : Const F →ᵣ B} {S : Scaling F D} {Δ : Disc S} {Z : Shape D} {y : Pt B}

end QuaternionForms.Position
