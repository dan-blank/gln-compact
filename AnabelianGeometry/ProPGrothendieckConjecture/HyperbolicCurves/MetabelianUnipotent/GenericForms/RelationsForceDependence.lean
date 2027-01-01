import AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.MetabelianUnipotent.Propositions.FormalCocycles
import AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.Assembly.InnerElements

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
open Filter Topology ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles
open scoped Matrix
variable {p : ℕ} [Fact p.Prime] {n : ℕ}
theorem frequently_rational_eval_ne_zero_on_line {F : Set (MvPolynomial (Fin n) (Qb p))} (c : F.Countable) (z : 0 ∉ F) (a : Fin n → Qb p) : ∃ h : Fin n → ℚ_[p],
    ∃ᶠ t in 𝓝 (0 : Qb p), t ∈ Set.range (algebraMap ℚ_[p] (Qb p)) ∧ ∀ f ∈ F, MvPolynomial.eval (a + t • (algebraMap ℚ_[p] (Qb p) ∘ h)) f ≠ 0 := by
  have ca := continuous_algebraMap ℚ_[p] (Qb p)
  obtain ⟨h, hh⟩ := (dense_biInter_of_isOpen (f := fun f => {h : Fin n → ℚ_[p] | MvPolynomial.eval (a + algebraMap ℚ_[p] (Qb p) ∘ h) f ≠ 0})
    (fun f _ => isOpen_ne.preimage (f.continuous_eval.comp (continuous_const.add (continuous_pi fun i => ca.comp (continuous_apply i))))) c fun f m => Metric.dense_iff.2 fun x r r0 => by
      by_contra o
      refine z (MvPolynomial.funext_set (p := f) (q := 0) (fun i => (fun u => a i + algebraMap ℚ_[p] (Qb p) u) '' Metric.ball (x i) r) (fun i => (infinite_of_mem_nhds _ (Metric.ball_mem_nhds _ r0)).image
        fun _ _ _ _ e => (algebraMap ℚ_[p] (Qb p)).injective (add_left_cancel e)) (fun w u => ?_) ▸ m)
      choose v v1 v2 using fun i => u i trivial
      rw [map_zero, ← funext v2]
      exact by_contra fun e => o ⟨v, by rw [ball_pi _ r0]; exact fun i _ => v1 i, e⟩).nonempty
  have d := (c.biUnion (t := fun f _ => {t : ℚ_[p] | MvPolynomial.eval (a + algebraMap ℚ_[p] (Qb p) t • (algebraMap ℚ_[p] (Qb p) ∘ h)) f = 0}) fun f m => by
    have e : ∀ t, (MvPolynomial.aeval (fun i => .C (a i) + .C (algebraMap ℚ_[p] (Qb p) (h i)) * .X) f : Polynomial (Qb p)).eval t = MvPolynomial.eval (a + t • (algebraMap ℚ_[p] (Qb p) ∘ h)) f := fun t => by
      clear m
      induction f using MvPolynomial.induction_on <;> simp [*, mul_comm t]
    simp only [← e]
    exact ((Polynomial.finite_setOfPred_isRoot fun o => Set.mem_iInter₂.1 hh f m (by simpa [o] using (e 1).symm)).preimage (algebraMap ℚ_[p] (Qb p)).injective.injOn).countable).dense_compl ℚ_[p]
  refine ⟨h, (ca.tendsto' 0 0 (map_zero _)).frequently ((mem_closure_iff_frequently.1 (d 0)).mono fun t o => ⟨⟨t, rfl⟩, fun f m e => o (Set.mem_biUnion m e)⟩)⟩
theorem exists_rational_dotProduct_of_notMem_span (K : Subfield (Qb p)) {v : Fin n → Qb p} {T : Set (Fin n → Qb p)} (k : ∀ w ∈ insert v T, ∀ i, w i ∈ K) (h : v ∉ Submodule.span (Qb p) T) :
    ∃ h : Fin n → Qb p, (∀ i, h i ∈ K) ∧ h ⬝ᵥ v ≠ 0 ∧ ∀ w ∈ T, h ⬝ᵥ w = 0 := by
  classical
  obtain ⟨φ, a, b⟩ := Submodule.exists_le_ker_of_notMem h
  obtain ⟨ψ, c⟩ := Module.Projective.exists_dual_ne_zero K a
  have e : ∀ w ∈ insert v T, (fun i => (ψ (φ (Pi.single i 1)) : Qb p)) ⬝ᵥ w = ψ (φ w) := fun w m => by
    rw [LinearMap.pi_apply_eq_sum_univ φ w, map_sum, AddSubmonoidClass.coe_finsetSum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [show w i • φ _ = (⟨w i, k w m i⟩ : K) • φ (Pi.single i 1) from congrArg (w i * φ ·) (funext fun j => by simp [Pi.single_apply, eq_comm]), map_smul, mul_comm]
    rfl
  exact ⟨fun i => ψ (φ (Pi.single i 1)), fun i => Subtype.prop _, by simpa [e v (.inl rfl)] using c, fun w m => by rw [e w (.inr m), show φ w = 0 from b (Submodule.subset_span m)]; simp⟩
variable {I I' M S S' : Type} [AddCommGroup M] (K : Subfield (Qb p)) (R : ℕ → AddSubgroup M) (St : (Fin n → Qb p) → S → Prop) (y : S → I → Fin n → Qb p) (k : S → I → M)
variable {K R St y k} {J : Set I}
end ProPGrothendieck.HyperbolicCurves
