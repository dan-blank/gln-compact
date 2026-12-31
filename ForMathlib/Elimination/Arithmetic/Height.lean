import ForMathlib.NumberField.Galois.AdjoinDegree
import ForMathlib.Elimination.DegreeHeightBounds
import ForMathlib.Elimination.Arithmetic.HeightBound
import ForMathlib.Elimination.Root.ChangeOfBasis
later_mathlib

open Set Height NumberField MvPolynomial

namespace Size

variable {σ : GrowthScale} {s g : ℕ}

theorem natDegree_minpoly_le_of_mem_smallRoots {k K : Type*} [Field k] [Field K] [Algebra k K]
    {a : K} (ha : a ∈ smallRoots g (range (algebraMap k K))) :
    IsIntegral k a ∧ (minpoly k a).natDegree ≤ g := by
  obtain ⟨p, small, ne,
    root⟩ : ∃ p ∈ smallPolyValues g (insert Polynomial.X (Polynomial.C '' (univ : Set k))),
      p ≠ 0 ∧ p.aeval a = 0 := by
    rw [← image_univ] at ha
    simpa [smallRoots, ← image_polynomialMap_smallPolyValues, -image_univ] using ha
  exact ⟨IsAlgebraic.isIntegral ⟨p, ne, root⟩, (Polynomial.natDegree_le_of_dvd
    (minpoly.dvd k a root) ne).trans (natDegree_le_of_mem_smallPolyValues small)⟩

theorem finrank_adjoin_le_of_subset_smallRoots {k K : Type*} [Field k] [Field K] [Algebra k K]
    {T : Finset K} (hT : ↑T ⊆ smallRoots g (range (algebraMap k K))) :
    FiniteDimensional k (IntermediateField.adjoin k (T : Set K)) ∧
      Module.finrank k (IntermediateField.adjoin k (T : Set K)) ≤ g ^ T.card := by
  choose integral natDegree_le using fun a (ha : a ∈ T) ↦
    natDegree_minpoly_le_of_mem_smallRoots (hT ha)
  refine ⟨IntermediateField.finiteDimensional_adjoin integral, ?_⟩
  simpa using IntermediateField.finrank_adjoin_le_pow_ncard T.finite_toSet integral natDegree_le

theorem finrank_adjoin_range_le {k K ι : Type*} [Field k] [Field K] [Algebra k K] [Fintype ι]
    {S : Set K} {x : ι → K}
    (hS : S ⊆ range (algebraMap k K)) (card : Fintype.card ι ≤ σ.dim s)
    (hx : ∀ i, x i ∈ smallRoots (σ s) S) :
    FiniteDimensional k (IntermediateField.adjoin k (range x)) ∧
      Module.finrank k (IntermediateField.adjoin k (range x)) ≤ σ (s + 1) := by
  classical
  rw [← Fintype.coe_image_univ]
  exact (finrank_adjoin_le_of_subset_smallRoots (Finset.forall_mem_image.2 fun i _ ↦
    smallRoots_mono le_rfl hS (hx i))).imp_right
    (·.trans (σ.pow_le_size_succ_of_le_dim le_rfl (Finset.card_image_le.trans card)))

end Size
