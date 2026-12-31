import Reciprocity.RegularWeight.Families.DistributionModules.KernelDefs
import Reciprocity.RegularWeight.LinearAlgebra.Matrices.TriangularModMaximalIdeal
import Reciprocity.RegularWeight.Families.DistributionModules.DoubleCosetContraction
import Reciprocity.RegularWeight.Families.DistributionModules.KernelModuleQuotients
import Reciprocity.RegularWeight.Families.DistributionModules.Filtration
import Reciprocity.RegularWeight.Families.Distributions.WeightedDivisibility
import Reciprocity.RegularWeight.Families.Distributions.TorsionCokernel
import Reciprocity.RegularWeight.Families.Classicality.ShortExactSequences
section

noncomputable section
namespace PhiModuleTheory.O.ArtinReesStrictness
open ChangeOfWeight ChangeOfWeight.TateRestrictedSeries PhiModuleTheory.D

variable {A : Type} [CommRing A] {Δ : Type} [Monoid Δ] {ϖ : A} {𝔪 : Ideal A} {B : Type} [CommRing B]
  [Algebra A B] {J J' : Type} {deg : J → ℕ} {deg' : J' → ℕ} {K : Δ → J → J → B}
  {K' : Δ → J' → J' → B} {M M' : ProfiniteCoefficientModule A Δ} {ε : M.X ≃ₗ[A] (J → B)} {ε' : M'.X ≃ₗ[A] (J' → B)}
  {T : J' → J → B}

theorem fil_low_mem (hK : Ker A Δ ϖ 𝔪 B J' deg' K') (hM : IsDistributionModule ϖ 𝔪 deg' K' M' ε') {k i : ℕ}
    {w : M'.X} (hw : w ∈ M'.F k) {j' : J'} (hj : deg' j' ≤ i) :
    ε' w j' ∈ (𝔪.map (algebraMap A B)) ^ (k - i) := by
  have h := (hM.fil k w).1 hw j'
  have h1 : Ideal.span {algebraMap A B ϖ ^ (k - deg' j')} ≤ (𝔪.map (algebraMap A B)) ^ (k - i) := by
    rw [Ideal.span_le, Set.singleton_subset_iff]
    exact Ideal.pow_le_pow_right (by omega)
      (Ideal.pow_mem_pow (Ideal.mem_map_of_mem _ hK.mem) _)
  have h2 : (𝔪 ^ k).map (algebraMap A B) ≤ (𝔪.map (algebraMap A B)) ^ (k - i) := by
    rw [Ideal.map_pow]
    exact Ideal.pow_le_pow_right (by omega)
  exact sup_le h1 h2 h

theorem pair_low (hK : Ker A Δ ϖ 𝔪 B J deg K) (hT : ∀ j' j, deg' j' ≠ deg j → T j' j = 0)
    (i : ℕ) (u : J → B) {j' : J'} (hj : deg' j' ≤ i) :
    pair ϖ (T j') u = ∑ j : (hK.lev i).toFinset, T j' j.1 * u j.1 := by
  have := hK.cpl
  have hS : ∀ j ∉ (hK.lev i).toFinset, T j' j * u j = 0 := by
    intro j hj'
    rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hj'
    rw [hT j' j (by omega), zero_mul]
  unfold pair
  rw [nsum_eq_sum_of_support_subset _ hS]
  exact (Finset.sum_coe_sort _ _).symm

theorem strict_low (hK : Ker A Δ ϖ 𝔪 B J deg K) (hK' : Ker A Δ ϖ 𝔪 B J' deg' K')
    (hM : IsDistributionModule ϖ 𝔪 deg K M ε) (hM' : IsDistributionModule ϖ 𝔪 deg' K' M' ε') [IsNoetherianRing B]
    (hT : ∀ j' j, deg' j' ≠ deg j → T j' j = 0) (g : M.X →ₗ[A] M'.X)
    (hg : ∀ x j', ε' (g x) j' = pair ϖ (T j') (ε x)) (i : ℕ) :
    ∃ k, ∀ x, g x ∈ M'.F k → ∃ v ∈ M.F i, g v = g x := by
  classical
  have hsm : ∀ j, j ∈ (hK.lev i).toFinset ↔ deg j ≤ i := fun j => by
    rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
  have hsm' : ∀ j', j' ∈ (hK'.lev i).toFinset ↔ deg' j' ≤ i := fun j' => by
    rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
  obtain ⟨c, hc⟩ := artin_rees_coord (𝔪.map (algebraMap A B))
    (Matrix.mulVecLin fun (j' : (hK'.lev i).toFinset) (j : (hK.lev i).toFinset) => T j'.1 j.1)
  refine ⟨2 * i + c, fun x hx => ?_⟩
  have hL : ∀ (v : (hK.lev i).toFinset → B) (j' : (hK'.lev i).toFinset),
      (Matrix.mulVecLin fun (j' : (hK'.lev i).toFinset) (j : (hK.lev i).toFinset) => T j'.1 j.1) v j'
        = ∑ j : (hK.lev i).toFinset, T j'.1 j.1 * v j := fun v j' => rfl
  obtain ⟨v', hv'I, hv'L⟩ := hc i (fun j => ε x j.1) fun j' => by
    rw [hL, ← pair_low hK hT i (ε x) ((hsm' j'.1).1 j'.2), ← hg]
    have := fil_low_mem hK' hM' hx ((hsm' j'.1).1 j'.2)
    rwa [show 2 * i + c - i = i + c by omega] at this
  let u : J → B := fun j => if h : j ∈ (hK.lev i).toFinset then v' ⟨j, h⟩ else ε x j
  have hu : ∀ j : (hK.lev i).toFinset, u j.1 = v' j := fun j => by simp only [u, dif_pos j.2]
  refine ⟨ε.symm u, ?_, ?_⟩
  · rw [hM.fil]
    intro j
    rw [LinearEquiv.apply_symm_apply]
    by_cases h : j ∈ (hK.lev i).toFinset
    · rw [hu ⟨j, h⟩, Ideal.map_pow]
      exact Ideal.mem_sup_right (hv'I _)
    · simp only [u, dif_neg h]
      rw [show i - deg j = 0 by rw [hsm] at h; omega, pow_zero, Ideal.span_singleton_one]
      exact Ideal.mem_sup_left Submodule.mem_top
  · apply ε'.injective
    funext j'
    rw [hg, hg, LinearEquiv.apply_symm_apply]
    by_cases hj' : deg' j' ≤ i
    · rw [pair_low hK hT i u hj', pair_low hK hT i (ε x) hj']
      have h1 := congrFun hv'L ⟨j', (hsm' j').2 hj'⟩
      rw [hL, hL] at h1
      rw [← h1]
      exact Finset.sum_congr rfl fun j _ => by rw [hu j]
    · unfold pair
      congr 1
      funext j
      by_cases h : j ∈ (hK.lev i).toFinset
      · rw [hT j' j (by rw [hsm] at h; omega), zero_mul, zero_mul]
      · simp only [u, dif_neg h]

end PhiModuleTheory.O.ArtinReesStrictness
end
end
section

noncomputable section
namespace PhiModuleTheory.O
open ChangeOfWeight ChangeOfWeight.TateRestrictedSeries PhiModuleTheory.D

theorem degreePreservingMapStrict₂ : DegreePreservingMapStrict := by
  intro A _ Δ _ ϖ 𝔪 B _ _ J J' deg deg' K K' M M' ε ε' T g hK hK' hM hM' _ hT hg hk hr
  refine ⟨⟨(LinearMap.ker g.1).subtype, fun δ v => rfl, fun i => ⟨i, fun v hv => hv⟩⟩,
    ⟨g.1.rangeRestrict, fun δ v => Subtype.ext (g.2.1 δ v), fun i => ?_⟩, ?_, ?_, ?_, ?_, ?_⟩
  · obtain ⟨k, hk'⟩ := g.2.2 i
    exact ⟨k, fun v hv => hk' v hv⟩
  · exact Subtype.val_injective
  · exact LinearMap.surjective_rangeRestrict g.1
  · show LinearMap.range (LinearMap.ker g.1).subtype = LinearMap.ker g.1.rangeRestrict
    rw [Submodule.range_subtype, LinearMap.ker_rangeRestrict]
  · exact fun i => ⟨i, fun v hv => hv⟩
  · intro i
    obtain ⟨k, hk'⟩ := ArtinReesStrictness.strict_low hK hK' hM hM' hT g.1 hg i
    refine ⟨k, fun w hw => ?_⟩
    obtain ⟨x, hx⟩ := w.2
    have hw' : g.1 x ∈ M'.F k := by rw [hx]; exact hw
    obtain ⟨v, hv, hgv⟩ := hk' x hw'
    exact ⟨v, hv, Subtype.ext (by rw [← hx, ← hgv]; rfl)⟩

end PhiModuleTheory.O
end
end
section

namespace PhiModuleTheory.O

theorem resolution_splicing_holds : ResolutionSplicing := poRes genIso genChain PhiModuleTheory.D.subQ

end PhiModuleTheory.O
end
