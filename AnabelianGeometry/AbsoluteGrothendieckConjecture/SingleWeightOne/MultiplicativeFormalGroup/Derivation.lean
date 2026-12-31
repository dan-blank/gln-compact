import AnabelianGeometry.AbsoluteGrothendieckConjecture.SingleWeightOne.MultiplicativeFormalGroup.Hasse.BinomialPowers
import AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.Invariants.SupNorm
import AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.Invariants.KummerSpectralNormMultiplicative
import AnabelianGeometry.AbsoluteGrothendieckConjecture.SingleWeightOne.MultiplicativeFormalGroup.Assembly.InverseMaps
import AnabelianGeometry.AbsoluteGrothendieckConjecture.MultiplicativeFormalGroupLeaf.LeafWitness.Radii

namespace AbsoluteGrothendieck.MultivariableSenOperator.Leaf

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.LeafBundles.LeafBundleExample AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.PadicBinomialSeries₄ AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.RankOneLeafWitness AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.RestrictionMapIdentities AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Key MvPowerSeries Finset

noncomputable section

variable {p : ℕ} [Fact p.Prime] {Cp : Type} [NontriviallyNormedField Cp]
    [IsUltrametricDist Cp] [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp]
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MulSemiringAction G Cp]

variable (S : W4Base p Cp G) (hgh : S.g = S.h)

theorem multiplicativeFormalGroup_lemma7 (hN : W4Norm S) {n : ℕ} {ι : Type*} (s : Finset ι) (y : ι → S.Ainf)
    (hy : ∀ i ∈ s, y i ∈ S.A n ⊤) {M : ℝ} (hM : 0 ≤ M) (hb : ∀ i ∈ s, S.snorm (y i) ≤ M) :
    S.snorm (∑ i ∈ s, y i) ≤ M := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    have hq : S.qnorm 0 ≤ 0 := by
      have hrep : (0 : AddMonoidAlgebra S.PS (padicRationalSpace p S.h)) ∈ AbsoluteGrothendieck.PadicPeriodAnalysis.PeriodInvariants.Snorm.tateRepresentatives S 0 :=
        ⟨fun _ => by simpa using Subring.zero_mem _, map_zero _⟩
      refine (AbsoluteGrothendieck.PadicPeriodAnalysis.PeriodInvariants.Snorm.qnorm_le_rep S hrep).trans
        (AbsoluteGrothendieck.PadicPeriodAnalysis.PeriodInvariants.Snorm.repNorm_le_of_forall_gauss_le S le_rfl fun a => ?_)
      simp [AbsoluteGrothendieck.PadicPeriodAnalysis.PeriodInvariants.Snorm.gauss_zero₂]
    exact (AbsoluteGrothendieck.PadicPeriodAnalysis.PeriodInvariants.Snorm.tate_snorm_le_qnorm S 0).trans (hq.trans hM)
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    refine (AbsoluteGrothendieck.PadicPeriodAnalysis.PeriodInvariants.Snorm.snorm_add_le S
      (AbsoluteGrothendieck.PadicPeriodAnalysis.PeriodInvariants.Snorm.A_le_R0 S n (hy a (Finset.mem_insert_self a s)))
      (AbsoluteGrothendieck.PadicPeriodAnalysis.PeriodInvariants.Snorm.A_le_R0 S n
        (Subring.sum_mem _ fun i hi => hy i (Finset.mem_insert_of_mem hi)))).trans (max_le ?_ ?_)
    · exact hb a (Finset.mem_insert_self a s)
    · exact ih (fun i hi => hy i (Finset.mem_insert_of_mem hi)) (fun i hi => hb i (Finset.mem_insert_of_mem hi))

variable {S hgh}

theorem multiplicativeFormalGroup_lemma2 {g : ℕ} (i : Fin g) : multiIndexTotalDegree (Finsupp.single i 1) = 1 := by
  simp [multiIndexTotalDegree]

theorem multiplicativeFormalGroup_lemma6 (hN : W4Norm S) {n : ℕ} (hT : S.T ⊆ (S.lat n : Set (padicRationalSpace p S.h)))
    (c : Cp) : S.snorm (S.mono 0 (C c)) ≤ ‖c‖ := by
  rw [((AbsoluteGrothendieck.PadicPeriodAnalysis.PeriodInvariants.KummerSupNorm.supNormMultiplicative_holds S) hN ⊤ isClosed_univ le_top n hT).2.1 (C c)
    (AbsoluteGrothendieck.PadicPeriodAnalysis.PeriodInvariants.Snorm.C_mem_restricted_top S c)]
  have h := AbsoluteGrothendieck.PadicPeriodAnalysis.PeriodInvariants.Snorm.gauss_C_mul₂ S c 1
  rw [mul_one] at h
  rw [h]
  exact mul_le_of_le_one_right (norm_nonneg _) (AbsoluteGrothendieck.PadicPeriodAnalysis.PeriodInvariants.Snorm.gauss_one_le S)

end

end AbsoluteGrothendieck.MultivariableSenOperator.Leaf
