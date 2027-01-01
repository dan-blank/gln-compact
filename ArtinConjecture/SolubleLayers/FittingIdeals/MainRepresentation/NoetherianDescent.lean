import ArtinConjecture.SolubleLayers.Algebra.CompleteLocalRings.Completeness

namespace ArtinSoluble.R.Main

open IsLocalRing

structure LocalExt (Λ : Type) [CommRing Λ] where
  A : Type
  [commRing : CommRing A]
  [isLocalRing : IsLocalRing A]
  [isNoetherianRing : IsNoetherianRing A]
  [isAdicComplete : IsAdicComplete (maximalIdeal A) A]
  [algebra : Algebra Λ A]
  isLocalHom : IsLocalHom (algebraMap Λ A)
  injective : Function.Injective (algebraMap Λ A)
  residue : ∀ a : A, ∃ l : Λ, a - algebraMap Λ A l ∈ maximalIdeal A

attribute [instance] LocalExt.commRing LocalExt.isLocalRing LocalExt.isNoetherianRing LocalExt.isAdicComplete
  LocalExt.algebra LocalExt.isLocalHom

variable {Λ B : Type} [CommRing Λ] [CommRing B] [Algebra Λ B]

theorem exists_eval {σ : Type} [Finite σ] (I : Ideal B) [IsAdicComplete I B] (a : σ → B) (ha : ∀ i, a i ∈ I) :
    ∃ e : MvPowerSeries σ Λ →ₐ[Λ] B, (∀ i, e (.X i) = a i) ∧
      ∀ f, e f - algebraMap Λ B (MvPowerSeries.constantCoeff f) ∈ I := by
  let _ : WithIdeal B := ⟨I⟩
  let _ : WithIdeal Λ := ⟨⊥⟩
  have : DiscreteTopology Λ := is_bot_adic_iff.1 rfl
  have hI : IsAdic I := rfl
  obtain ⟨_, _⟩ := hI.isAdicComplete_iff.1 ‹_›
  have : ContinuousSMul Λ B := continuousSMul_of_algebraMap _ _ continuous_of_discreteTopology
  have h : MvPowerSeries.HasEval a := ⟨fun i => WithIdeal.isTopologicallyNilpotent_of_mem (ha i), by simp⟩
  refine ⟨MvPowerSeries.aeval h, fun i => by simp [MvPowerSeries.coe_aeval], fun f => ?_⟩
  classical
  have hs := (MvPowerSeries.hasSum_aeval (R := Λ) h f).sub
    (hasSum_ite_eq (0 : σ →₀ ℕ) (algebraMap Λ B (MvPowerSeries.constantCoeff f)))
  have hc : IsClosed (I : Set B) := AddSubgroup.isClosed_of_isOpen I.toAddSubgroup (by
    simpa using (isAdic_iff.1 hI).1 1)
  refine hc.mem_of_tendsto hs (.of_forall fun s => I.sum_mem fun d _ => ?_)
  by_cases hd : d = 0
  · simp [hd, Algebra.smul_def]
  · obtain ⟨i, hi⟩ := Finsupp.support_nonempty_iff.2 hd
    simp only [hd, if_false, sub_zero]
    exact I.smul_of_tower_mem _ (Ideal.prod_mem _ hi
      (I.pow_mem_of_mem (ha i) _ (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.1 hi))))

variable [IsLocalRing Λ] [IsNoetherianRing Λ] [IsAdicComplete (maximalIdeal Λ) Λ]

variable (I : Ideal B) [IsAdicComplete I B] (hinj : Function.Injective (algebraMap Λ B))
  (hI : maximalIdeal Λ ≤ (I.comap (algebraMap Λ B)).radical)

include hinj hI

end ArtinSoluble.R.Main
