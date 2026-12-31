import AnabelianGeometry.AbsoluteGrothendieckConjecture.SenModuleBundle.IdempotentImage.FixedVectors
import AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.LeafBundleTheorem.Connection
import AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.LeafBundleTheorem.PowerSeriesDecomposition

namespace AbsoluteGrothendieck.SenModuleBundle.IdempotentImage

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.SenModuleBundle.Stmt MvPowerSeries Matrix

noncomputable section

section Mem

variable {A : Type*} [CommRing A] {R : ℕ} (Sg : Subring A)

theorem mulVec_mem' {n : ℕ} {M : Matrix (Fin n) (Fin n) A} {v : Fin n → A}
    (hM : ∀ i j, M i j ∈ Sg) (hv : ∀ j, v j ∈ Sg) (i : Fin n) : (M *ᵥ v) i ∈ Sg := by
  simp only [Matrix.mulVec, dotProduct]
  exact Sg.sum_mem fun j _ => Sg.mul_mem (hM i j) (hv j)

theorem reindex_fromBlocks_entry_mem {P Q M N : Matrix (Fin R) (Fin R) A} (hP : ∀ i j, P i j ∈ Sg)
    (hQ : ∀ i j, Q i j ∈ Sg) (hM : ∀ i j, M i j ∈ Sg) (hN : ∀ i j, N i j ∈ Sg) (i j : Fin (R + R)) :
    Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks P Q M N) i j ∈ Sg := by
  rw [Matrix.reindex_apply, Matrix.submatrix_apply]
  rcases finSumFinEquiv.symm i with a | a <;> rcases finSumFinEquiv.symm j with b | b
  · exact hP a b
  · exact hQ a b
  · exact hM a b
  · exact hN a b

end Mem

variable {p : ℕ} [Fact p.Prime] {Cp : Type} [NontriviallyNormedField Cp]
    [IsUltrametricDist Cp] [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp]
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MulSemiringAction G Cp]

theorem isDomain_mvPowerSeries_fin (n : ℕ) : IsDomain (MvPowerSeries (Fin n) Cp) :=
  NoZeroDivisors.to_isDomain _

theorem leafFunctionData_sF_ne_zero {S : W4Base p Cp G} {L : LeafData S} (Y : leafFunctionData S L) : Y.sF ≠ 0 := by
  intro h
  have h1 := Y.leafDeriv_leafCoord
  rw [h, map_zero] at h1
  exact zero_ne_one h1

end

end AbsoluteGrothendieck.SenModuleBundle.IdempotentImage
