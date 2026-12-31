import Mathlib

noncomputable section

namespace PadicSections
namespace G
namespace TracePowersEigenvalues

open Polynomial Module

variable {K : Type} [Field K] [IsAlgClosed K] {V : Type} [AddCommGroup V] [Module K V] [FiniteDimensional K V]

theorem nil_pow_sub (f : End K V) (μ : K) (hN : IsNilpotent (f - algebraMap K (End K V) μ)) (m : ℕ) :
    IsNilpotent (f ^ m - algebraMap K (End K V) (μ ^ m)) := by
  set y := algebraMap K (End K V) μ
  have hc : Commute f y := (Algebra.commutes μ f).symm
  have e := hc.mul_geom_sum₂ m
  rw [map_pow]
  rw [← e]
  apply Commute.isNilpotent_mul_right _ hN
  apply Commute.sum_right
  intro i _
  apply Commute.mul_right
  · exact Commute.pow_right (Commute.sub_left (Commute.refl f) hc.symm) _
  · exact Commute.pow_right (Commute.sub_left hc (Commute.refl y)) _

theorem trace_pow_of_nil {W : Type} [AddCommGroup W] [Module K W] [FiniteDimensional K W] (g : End K W) (μ : K)
    (hN : IsNilpotent (g - algebraMap K (End K W) μ)) (m : ℕ) :
    LinearMap.trace K W (g ^ m) = (finrank K W : K) * μ ^ m := by
  have h2 := nil_pow_sub g μ hN m
  have h3 := (LinearMap.isNilpotent_trace_of_isNilpotent h2).eq_zero
  rw [map_sub, sub_eq_zero] at h3
  rw [h3, Algebra.algebraMap_eq_smul_one, map_smul, LinearMap.trace_one, smul_eq_mul, mul_comm]

theorem hmaps (f : End K V) (μ : K) : ∀ x ∈ f.maxGenEigenspace μ, f x ∈ f.maxGenEigenspace μ :=
  fun _ hx => f.mapsTo_maxGenEigenspace_of_comm (Commute.refl f) μ hx

theorem trace_restrict_pow (f : End K V) (μ : K) (m : ℕ) :
    LinearMap.trace K _ ((f.restrict (hmaps f μ)) ^ m) =
      (finrank K (f.maxGenEigenspace μ) : K) * μ ^ m := by
  apply trace_pow_of_nil
  have hN := f.isNilpotent_restrict_maxGenEigenspace_sub_algebraMap μ
  convert hN using 1
  ext x
  simp [LinearMap.restrict_apply, Algebra.algebraMap_eq_smul_one]

theorem memSet (f : End K V) (μ : K) : f.maxGenEigenspace μ ≠ ⊥ ↔ μ ∈ f.charpoly.roots := by
  have h0 : f.charpoly ≠ 0 := (LinearMap.charpoly_monic f).ne_zero
  rw [mem_roots h0, ← rootMultiplicity_pos h0, ← f.finrank_maxGenEigenspace_eq,
    Nat.pos_iff_ne_zero, Ne, Ne, Submodule.finrank_eq_zero]

theorem trace_pow_end (f : End K V) (m : ℕ) :
    LinearMap.trace K V (f ^ m) = (f.charpoly.roots.map (· ^ m)).sum := by
  classical
  have hI : DirectSum.IsInternal f.maxGenEigenspace :=
    (DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top _).mpr
      ⟨f.independent_maxGenEigenspace, f.iSup_maxGenEigenspace_eq_top⟩
  have hN : {μ | f.maxGenEigenspace μ ≠ ⊥}.Finite := by
    apply (f.charpoly.roots.toFinset.finite_toSet).subset
    intro μ hμ
    exact Multiset.mem_toFinset.mpr ((memSet f μ).mp hμ)
  have hf : ∀ μ, Set.MapsTo (f ^ m) (f.maxGenEigenspace μ) (f.maxGenEigenspace μ) :=
    fun μ => f.mapsTo_maxGenEigenspace_of_comm (Commute.pow_right (Commute.refl f) m) μ
  rw [LinearMap.trace_eq_sum_trace_restrict' hI hN hf]
  have hs : hN.toFinset = f.charpoly.roots.toFinset := by
    ext μ
    rw [Set.Finite.mem_toFinset]
    rw [Multiset.mem_toFinset]
    exact memSet f μ
  rw [hs, Finset.sum_multiset_map_count]
  apply Finset.sum_congr rfl
  intro μ _
  have e1 : (f ^ m).restrict (hf μ) = (f.restrict (hmaps f μ)) ^ m := (Module.End.pow_restrict m _).symm
  rw [e1, trace_restrict_pow, f.finrank_maxGenEigenspace_eq, count_roots, nsmul_eq_mul]

theorem mat_trace_pow {e : ℕ} (B : Matrix (Fin e) (Fin e) K) (m : ℕ) :
    (B ^ m).trace = (B.charpoly.roots.map (· ^ m)).sum := by
  have h1 := trace_pow_end (Matrix.toLin' B) m
  rw [Matrix.charpoly_toLin', ← Matrix.toLin'_pow,
    LinearMap.trace_eq_matrix_trace K (Pi.basisFun K (Fin e)), LinearMap.toMatrix_eq_toMatrix',
    LinearMap.toMatrix'_toLin'] at h1
  exact h1

end TracePowersEigenvalues
end G
end PadicSections
