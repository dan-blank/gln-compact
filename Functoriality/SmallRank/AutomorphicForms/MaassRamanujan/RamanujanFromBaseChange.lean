import Functoriality.SmallRank.AutomorphicForms.MaassRamanujan.SatakeParameters
import Functoriality.SmallRank.Statements.BaseChangeAndInduction.ConverseTheorem
open NumberField IsDedekindDomain Filter Matrix
open scoped Classical
noncomputable section
namespace AutomorphicTensorProduct
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement BaseChangeAndInduction
open AutomorphicComparison (Rp GLv)
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm IsGenericClass)
theorem norm_eq_one_of_mem_multisetTensorPow {s : Multiset ℂ} (h : ∀ a ∈ s, ‖a‖ = 1) : ∀ j, ∀ b ∈ multisetTensorPow s j, ‖b‖ = 1
  | 0, b, hb => by
    rw [multisetTensorPow, Multiset.mem_singleton] at hb; simp [hb]
  | j + 1, b, hb => by
    obtain ⟨a, ha, hb⟩ := Multiset.mem_bind.1 hb
    obtain ⟨c, hc, rfl⟩ := Multiset.mem_map.1 hb
    rw [norm_mul, h a ha, norm_eq_one_of_mem_multisetTensorPow h j c hc, one_mul]
theorem pow_of (T : TensorMaassType) (P : ExistsTemperedSplitPlace) (I : In) (F : Fl) : Pow := by
  intro _ k _ _ π u₁ u₂ hb hM j
  have cc : ∀ v : Pl k, cv (cv v) = v := fun v => ((F.split k k k (le_refl k) (le_refl k)).2.2.2.2.1 v).1
  induction j with
  | zero => exact ⟨oneI k, isIsobaricTensorPower_zero I.glob π⟩
  | succ j ih =>
    obtain ⟨Y, uY, rY, sY⟩ := ih
    have inf : {u | Split u ∧ AllUnitaryChars (isobaricSupport Y u) ∧ AllUnitaryChars (supp (localComponentClass π u))}.Infinite := by
      intro hfin
      obtain ⟨u, hu, sp, s1, s2, ht⟩ := P k π hfin.toFinset hM.1
      obtain ⟨a, b⟩ := sY u s1 s2
      refine hu (hfin.mem_toFinset.2 ⟨sp, unitarySupport_isobaric_of_satake_norm_one I.glob a ?_, unitarySupport_of_satake_norm_one I.glob two_pos s1 ht⟩)
      rw [b]; exact norm_eq_one_of_mem_multisetTensorPow ht j
    have hs : ∀ v, Split v ∨ SphI Y v := fun v => by
      by_cases h : Split v
      · exact Or.inl h
      · right
        have e : cv v = v := not_not.1 h
        have s := (hM.2.2.2 v).resolve_left h
        exact (sY v s (by rw [e]; exact s)).1
    obtain ⟨B, uB, rB, sB⟩ := T k π u₁ u₂ Y hb hM uY hs inf
    refine ⟨B, uB, by rw [rB, rY]; ring, fun v s1 s2 => ?_⟩
    have a := sY v s1 s2
    have b := sY (cv v) s2 (by rwa [cc])
    obtain ⟨c, d⟩ := sB v s1 s2 a.1 b.1
    exact ⟨c, by rw [d, a.2]; rfl⟩
theorem le_one_of_pow {r q : ℝ} (h : ∀ j : ℕ, r ^ (2 * j) < q) : r ≤ 1 := by
  by_contra c
  have c1 : 1 < r := not_le.1 c
  obtain ⟨j, hj⟩ := pow_unbounded_of_one_lt q c1
  have := h j
  have := pow_le_pow_right₀ c1.le (show j ≤ 2 * j by omega)
  linarith
end AutomorphicTensorProduct
