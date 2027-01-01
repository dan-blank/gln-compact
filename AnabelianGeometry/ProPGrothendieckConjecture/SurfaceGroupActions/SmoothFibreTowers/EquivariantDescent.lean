import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.Statements.PeriodMatrix

noncomputable section
namespace ProPGrothendieck.SurfaceActionLimitTower.J
open Filter MvPolynomial Metric ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles ProPGrothendieck.SurfaceActionWeightCriterion ProPGrothendieck.SurfaceActionLimitTower.C Classical
open scoped Pointwise Matrix IntermediateField

theorem eq_desc_le {k K n : Type} [Field k] [Field K] [Algebra k K] (J J' : Submodule k (n → k))
    (H : Submodule.span K (((algebraMap k K) ∘ ·) '' (J : Set (n → k))) ≤ Submodule.span K (((algebraMap k K) ∘ ·) '' (J' : Set (n → k)))) : J ≤ J' := by
  obtain ⟨l, hl⟩ := (Algebra.linearMap k K).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.2 (algebraMap k K).injective)
  have hl1 : ∀ a, l (algebraMap k K a) = a := fun a => LinearMap.congr_fun hl a
  have key : ∀ u ∈ Submodule.span K (((algebraMap k K) ∘ ·) '' (J' : Set (n → k))), ∀ c : K, (fun i => l (c * u i)) ∈ J' := by
    intro u hu
    induction hu using Submodule.span_induction with
    | mem u hu =>
      obtain ⟨w, hw, rfl⟩ := hu
      intro c
      have : (fun i => l (c * ((algebraMap k K) ∘ w) i)) = l c • w := by
        funext i
        simp only [Function.comp, Pi.smul_apply, smul_eq_mul]
        rw [mul_comm c, ← Algebra.smul_def, map_smul, smul_eq_mul, mul_comm]
      rw [this]; exact J'.smul_mem _ hw
    | zero => intro c; simp only [Pi.zero_apply, mul_zero, map_zero]; exact J'.zero_mem
    | add u v _ _ hu hv =>
      intro c
      simp only [Pi.add_apply, mul_add, map_add]
      exact J'.add_mem (hu c) (hv c)
    | smul a u _ hu =>
      intro c
      simp only [Pi.smul_apply, smul_eq_mul, ← mul_assoc]
      exact hu _
  intro v hv
  have := key _ (H (Submodule.subset_span ⟨v, hv, rfl⟩)) 1
  simpa [hl1] using this

theorem eval_eq_mul_eval_of_isNormalisedPullback {p : ℕ} [Fact p.Prime] {h : ℕ} {F : MvPolynomial (Fin h ⊕ Fin h) (Qb p)} {A : Matrix (Fin h) (Ix h) ℂ_[p]}
    {F' : MvPolynomial (Ix h ⊕ Ix h) ℂ_[p]} (H : IsNormalisedPullback F A F') : ∃ c : ℂ_[p], c ≠ 0 ∧
    ∀ a b, eval (Sum.elim a b) F' = c * eval (Sum.elim (A *ᵥ a) (A *ᵥ b)) (map (algebraMap _ ℂ_[p]) F) := by
  obtain ⟨-, ⟨e, he⟩, c, hc⟩ := H
  refine ⟨c, ?_, hc⟩
  rintro rfl
  have : F' = 0 := MvPolynomial.funext fun y => by
    have := hc (y ∘ .inl) (y ∘ .inr)
    simpa [NodalCurveReduction.e2] using this
  simp [this] at he

end ProPGrothendieck.SurfaceActionLimitTower.J
