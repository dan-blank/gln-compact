import AnabelianGeometry.AbsoluteGrothendieckConjecture.AlmostOrthogonalBases.ConnectionBounds.Statement
import AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorRankOne.ConnectionEigenvectors.Eigenvectors
import AnabelianGeometry.AbsoluteGrothendieckConjecture.SenModuleBundle.ConnectionBound.RestrictedConnection
import AnabelianGeometry.AbsoluteGrothendieckConjecture.SingleWeightOne.MultiplicativeFormalGroup.Derivation
import AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.Invariants.KummerSpectralNormMultiplicative

namespace AbsoluteGrothendieck.UniformSenBounds.Core

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.Defs.W4Base AbsoluteGrothendieck.PadicPeriodAnalysis.PeriodInvariants.Snorm MvPowerSeries Finset

noncomputable section

variable {p : ℕ} [Fact p.Prime] {Cp : Type} [NontriviallyNormedField Cp]
    [IsUltrametricDist Cp] [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp]
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MulSemiringAction G Cp] {S : W4Base p Cp G}

theorem weighted_downward_induction_bound (hN : W4Norm S) {n k : ℕ} (K c M s : ℝ) (hc : 0 < c) (hM : 0 ≤ M) (hs : 0 ≤ s)
    (nb : Fin k → ℝ) (hnb : ∀ j, 0 ≤ nb j) (g Dp : Fin k → S.Ainf) (ee : Fin k → Fin k → S.Ainf)
    (hg : ∀ j, g j ∈ S.A n ⊤) (hDp : ∀ j, Dp j ∈ S.A n ⊤) (hee : ∀ j i, ee j i ∈ S.A n ⊤)
    (hh : ∀ i, S.snorm (Dp i + ∑ j ∈ univ.filter (fun j => i < j), g j * ee j i) * nb i ≤
      K * (s * M))
    (heeb : ∀ j i, i < j → S.snorm (ee j i) * nb i ≤ K * (s * nb j))
    (hD : ∀ i, c * s * S.snorm (g i) ≤ S.snorm (Dp i)) :
    ∀ i : Fin k, s * (S.snorm (g i) * nb i) ≤ (max K 0 / c + 1) ^ (k - i.val) * (s * M) := by
  set Kp := max K 0 with hKp
  set a := Kp / c + 1 with ha
  set M' := s * M with hM'
  have hM0 : 0 ≤ M' := mul_nonneg hs hM
  have hKp0 : 0 ≤ Kp := le_max_right _ _
  have ha1 : 1 ≤ a := by
    have : 0 ≤ Kp / c := div_nonneg hKp0 hc.le
    linarith
  have hca : Kp ≤ c * a := by
    rw [ha, mul_add, mul_div_cancel₀ _ hc.ne', mul_one]; linarith
  have key : ∀ m, ∀ i : Fin k, k - i.val = m → s * (S.snorm (g i) * nb i) ≤ a ^ m * M' := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      intro i hi
      by_cases hb0 : nb i ≤ 0
      · have h1 : s * (S.snorm (g i) * nb i) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos hs
            (mul_nonpos_of_nonneg_of_nonpos (snorm_nonneg S _) hb0)
        exact h1.trans (mul_nonneg (pow_nonneg (by linarith) _) hM0)
      have hbpos : 0 < nb i := not_le.1 hb0
      have hm1 : 1 ≤ m := by have := i.isLt; omega
      set B := Kp * (a ^ (m - 1) * M') with hB
      have hB0 : 0 ≤ B := mul_nonneg hKp0 (mul_nonneg (pow_nonneg (by linarith) _) hM0)
      have hterm : ∀ j ∈ univ.filter (fun j => i < j),
          S.snorm (g j * ee j i) ≤ B / nb i := by
        intro j hj
        have hij : i < j := (Finset.mem_filter.1 hj).2
        have hjm : k - j.val < m := by
          have := j.isLt; have : i.val < j.val := hij; omega
        have hIH := ih _ hjm j rfl
        have hpow : a ^ (k - j.val) ≤ a ^ (m - 1) := pow_le_pow_right₀ ha1 (by omega)
        have hgj : s * (S.snorm (g j) * nb j) ≤ a ^ (m - 1) * M' :=
          hIH.trans (mul_le_mul_of_nonneg_right hpow hM0)
        rw [le_div_iff₀ hbpos]
        have hmul := snorm_mul_le S (A_le_R0 S n (hg j)) (A_le_R0 S n (hee j i))
        have hcj : S.snorm (ee j i) * nb i ≤ Kp * (s * nb j) :=
          (heeb j i hij).trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
            (mul_nonneg hs (hnb j)))
        calc S.snorm (g j * ee j i) * nb i ≤ S.snorm (g j) * S.snorm (ee j i) * nb i :=
              mul_le_mul_of_nonneg_right hmul hbpos.le
          _ = S.snorm (g j) * (S.snorm (ee j i) * nb i) := by ring
          _ ≤ S.snorm (g j) * (Kp * (s * nb j)) :=
              mul_le_mul_of_nonneg_left hcj (snorm_nonneg S _)
          _ = Kp * (s * (S.snorm (g j) * nb j)) := by ring
          _ ≤ Kp * (a ^ (m - 1) * M') := mul_le_mul_of_nonneg_left hgj hKp0
      set T := ∑ j ∈ univ.filter (fun j => i < j), g j * ee j i with hT
      have hTmem : T ∈ S.A n ⊤ := sum_mem fun j _ => mul_mem (hg j) (hee j i)
      have hTle : S.snorm T ≤ B / nb i :=
        AbsoluteGrothendieck.MultivariableSenOperator.Leaf.multiplicativeFormalGroup_lemma7 (S := S) hN _ _
          (fun j _ => mul_mem (hg j) (hee j i)) (div_nonneg hB0 hbpos.le) hterm
      have hTb : S.snorm T * nb i ≤ B := by
        have := mul_le_mul_of_nonneg_right hTle hbpos.le
        rwa [div_mul_cancel₀ _ hbpos.ne'] at this
      have hDg : Dp i = (Dp i + T) - T := by rw [add_sub_cancel_right]
      have hmax : S.snorm (Dp i) ≤ max (S.snorm (Dp i + T)) (S.snorm T) := by
        rw [hDg]
        rw [add_sub_cancel_right]
        have h := AbsoluteGrothendieck.SenModuleBundle.Bd.snorm_sub S (add_mem (hDp i) hTmem) hTmem
        rwa [add_sub_cancel_right] at h
      have hpow1 : 1 ≤ a ^ (m - 1) := one_le_pow₀ ha1
      have hKM : K * M' ≤ B := by
        calc K * M' ≤ Kp * M' := mul_le_mul_of_nonneg_right (le_max_left _ _) hM0
          _ = Kp * (1 * M') := by ring
          _ ≤ B := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hpow1 hM0) hKp0
      have hcg : c * (s * (S.snorm (g i) * nb i)) ≤ B := by
        calc c * (s * (S.snorm (g i) * nb i)) = (c * s * S.snorm (g i)) * nb i := by ring
          _ ≤ S.snorm (Dp i) * nb i := mul_le_mul_of_nonneg_right (hD i) hbpos.le
          _ ≤ max (S.snorm (Dp i + T)) (S.snorm T) * nb i :=
              mul_le_mul_of_nonneg_right hmax hbpos.le
          _ = max (S.snorm (Dp i + T) * nb i) (S.snorm T * nb i) :=
              max_mul_of_nonneg _ _ hbpos.le
          _ ≤ B := max_le ((hh i).trans hKM) hTb
      have hBle : B ≤ c * (a ^ m * M') := by
        have hm' : a ^ m = a * a ^ (m - 1) := by
          rw [← pow_succ']; congr 1; omega
        rw [hm', hB]
        have hx : 0 ≤ a ^ (m - 1) * M' := mul_nonneg (pow_nonneg (by linarith) _) hM0
        calc Kp * (a ^ (m - 1) * M') ≤ (c * a) * (a ^ (m - 1) * M') :=
              mul_le_mul_of_nonneg_right hca hx
          _ = c * (a * a ^ (m - 1) * M') := by ring
      exact le_of_mul_le_mul_left (hcg.trans hBle) hc
  exact fun i => key _ i rfl

end

end AbsoluteGrothendieck.UniformSenBounds.Core
