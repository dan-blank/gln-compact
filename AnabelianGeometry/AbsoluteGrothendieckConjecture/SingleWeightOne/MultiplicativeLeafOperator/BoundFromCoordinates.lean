import AnabelianGeometry.AbsoluteGrothendieckConjecture.SingleWeightOne.MultiplicativeLeafOperator.ActionMatrices
import AnabelianGeometry.AbsoluteGrothendieckConjecture.SingleWeightOne.MultiplicativeFormalGroup.Surjectivity.RootElements

namespace AbsoluteGrothendieck.MultivariableSenOperator.MultiplicativeLeafOperator

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.ComponentDecomposition.PartA AbsoluteGrothendieck.PadicPeriodAnalysis.PeriodInvariants.Snorm AbsoluteGrothendieck.PadicPeriodAnalysis.PeriodInvariants.KummerSupNorm AbsoluteGrothendieck.PadicPeriodAnalysis.KummerTheory AbsoluteGrothendieck.MultivariableSenOperator.Leaf
  MvPowerSeries Filter Topology

noncomputable section

variable {p : ℕ} [Fact p.Prime] {Cp : Type} [NontriviallyNormedField Cp]
    [IsUltrametricDist Cp] [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp]
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MulSemiringAction G Cp]
variable {S : W4Base p Cp G} {L : LeafData S} (Y : leafFunctionData S L)

theorem C_mem_tateAlgebraEqualRadius (r : ℝ) (a : Cp) : (C a : S.PS) ∈ tateAlgebraEqualRadius Cp S.g r :=
  isRestricted_C _ a

theorem leaf_jt_zero {n : ℕ} (hn : L.n0 ≤ n) : Y.jt n 0 = 0 := by
  have := Y.jt_C n hn 0
  rw [map_zero] at this
  rw [this, W4Base.mono, AddMonoidAlgebra.single_zero, map_zero]

theorem leaf_jt_one {n : ℕ} (hn : L.n0 ≤ n) : Y.jt n 1 = 1 := by
  have := Y.jt_C n hn 1
  rw [map_one] at this
  rw [this, mono_zero_one]

theorem leaf_jt_sum {n : ℕ} (hn : L.n0 ≤ n) {ι : Type*} (s : Finset ι) (F : ι → S.PS)
    (hF : ∀ i ∈ s, F i ∈ tateAlgebraEqualRadius Cp S.g (Y.rho n)) :
    Y.jt n (∑ i ∈ s, F i) = ∑ i ∈ s, Y.jt n (F i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty, Finset.sum_empty, leaf_jt_zero Y hn]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    have hs : ∑ i ∈ s, F i ∈ tateAlgebraEqualRadius Cp S.g (Y.rho n) :=
      Subring.sum_mem _ fun i hi => hF i (Finset.mem_insert_of_mem hi)
    rw [Y.jt_add n hn _ (hF a (Finset.mem_insert_self a s)) _ hs,
      ih fun i hi => hF i (Finset.mem_insert_of_mem hi)]

theorem leaf_jt_prod {n : ℕ} (hn : L.n0 ≤ n) {ι : Type*} (s : Finset ι) (F : ι → S.PS)
    (hF : ∀ i ∈ s, F i ∈ tateAlgebraEqualRadius Cp S.g (Y.rho n)) :
    Y.jt n (∏ i ∈ s, F i) = ∏ i ∈ s, Y.jt n (F i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty, Finset.prod_empty, leaf_jt_one Y hn]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have hs : ∏ i ∈ s, F i ∈ tateAlgebraEqualRadius Cp S.g (Y.rho n) :=
      Subring.prod_mem _ fun i hi => hF i (Finset.mem_insert_of_mem hi)
    rw [Y.jt_mul n hn _ (hF a (Finset.mem_insert_self a s)) _ hs,
      ih fun i hi => hF i (Finset.mem_insert_of_mem hi)]

theorem leaf_jt_pow {n : ℕ} (hn : L.n0 ≤ n) (f : S.PS) (hf : f ∈ tateAlgebraEqualRadius Cp S.g (Y.rho n))
    (k : ℕ) : Y.jt n (f ^ k) = Y.jt n f ^ k := by
  have := leaf_jt_prod Y hn (Finset.range k) (fun _ => f) (fun _ _ => hf)
  simpa using this

theorem monomial_eq_C_mul_prod_X_pow (I : Fin S.g →₀ ℕ) (a : Cp) :
    (monomial I a : S.PS) = C a * ∏ i, (X i : S.PS) ^ I i := by
  rw [← Finsupp.prod_fintype I (fun i k => (X i : S.PS) ^ k) (fun _ => pow_zero _),
    ← MvPowerSeries.monomial_one_eq, ← monomial_zero_eq_C_apply, monomial_mul_monomial, zero_add,
    mul_one]

end

end AbsoluteGrothendieck.MultivariableSenOperator.MultiplicativeLeafOperator
