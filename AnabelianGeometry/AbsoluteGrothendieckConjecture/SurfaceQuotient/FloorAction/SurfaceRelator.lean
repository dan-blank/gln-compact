import AnabelianGeometry.AbsoluteGrothendieckConjecture.SurfaceQuotient.FloorAction.CompactGeneration

namespace AbsoluteGrothendieck.SurfaceGroupFreeCover
open AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.DeterminantFactorization MvPowerSeries
noncomputable section
variable {p : ℕ} [Fact p.Prime]

section Aug
variable {h : ℕ}

theorem ac_X_grp (k : Fin h) : (X k : padicIntMvPowerSeries p h) = grp p (Pi.single k 1) - 1 := by
  rw [(w64_GR p h).2.2.2.1 k]; ring

theorem ac_grp_smul (a : Fin h → ℤ_[p]) (c : ℤ_[p]) :
    ∃ q : padicIntMvPowerSeries p h, grp p (c • a) - 1 = (grp p a - 1) * q := by
  obtain ⟨R, hR⟩ := ((groupRingSubstitutionRules_holds p).2 1 h (fun _ : Fin 1 => a)).1
  have hpush := ((groupRingSubstitutionRules_holds p).2 1 h (fun _ : Fin 1 => a)).2.1
  obtain ⟨q0, hq0⟩ : (X 0 : padicIntMvPowerSeries p 1) ∣ grp p ![c] - 1 := by
    rw [X_dvd_iff]; intro m hm
    have : m = 0 := Finsupp.ext fun i => by fin_cases i; simpa using hm
    subst this
    rw [coeff_zero_eq_constantCoeff]; simp [((w64_GR p 1).2.2.1 ![c]).1]
  refine ⟨R q0, ?_⟩
  have e1 : R (grp p ![c]) = grp p (c • a) := by
    rw [hR, hpush]; congr 1; funext j; simp [Matrix.vecMul, dotProduct]
  have e2 : R (X 0) = grp p a - 1 := by
    rw [ac_X_grp, map_sub, map_one, hR, hpush]; congr 2; funext j; simp [Matrix.vecMul, dotProduct]
  rw [← e1, ← e2, ← map_one R, ← map_sub, hq0, map_mul]

theorem ac_X_mem {ι : Type} [Fintype ι] (δ : ι → Fin h → ℤ_[p])
    (hsp : ∀ a : Fin h → ℤ_[p], ∃ c : ι → ℤ_[p], a = ∑ r, c r • δ r) (k : Fin h) :
    (X k : padicIntMvPowerSeries p h) ∈ Ideal.span (Set.range fun r => th p (δ r) - 1) := by
  set S := Ideal.span (Set.range fun r => th p (δ r) - 1)
  have hP : ∀ c : ι → ℤ_[p], grp p (∑ r, c r • δ r) - 1 ∈ S := by
    intro c
    refine Finset.sum_induction _ (fun a => grp p a - 1 ∈ S) (fun a b ha hb => ?_) ?_ (fun r _ => ?_)
    · rw [(w64_GR p h).2.1]
      have : grp p a * grp p b - 1 = (grp p a - 1) * grp p b + (grp p b - 1) := by ring
      rw [this]; exact S.add_mem (S.mul_mem_right _ ha) hb
    · rw [(w64_GR p h).1, sub_self]; exact S.zero_mem
    · obtain ⟨q, hq⟩ := ac_grp_smul (δ r) (c r)
      rw [hq]; exact S.mul_mem_right _ (Ideal.subset_span ⟨r, rfl⟩)
  obtain ⟨c, hc⟩ := hsp (Pi.single k 1)
  rw [ac_X_grp, hc]; exact hP c
end Aug

end
end AbsoluteGrothendieck.SurfaceGroupFreeCover
