import Mathlib
import Functoriality.SmallRank.Adeles.AdelicGroups.LocalField
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Topology
open scoped RestrictedProduct
noncomputable section
namespace ArtinGaloisProofs.LevelSubgroupCompactOpen
variable {K : Type} [Field K] [NumberField K]

theorem int_compact (v : HeightOneSpectrum (𝓞 K)) :
    IsCompact (v.adicCompletionIntegers K : Set (v.adicCompletion K)) := by
  have e : (v.adicCompletionIntegers K : Set (v.adicCompletion K)) = {x | ‖x‖ ≤ 1} := Set.ext fun x => SymplecticTransfer.mem_int_iff x
  rw [e]; exact SymplecticTransfer.isCompact_int v

theorem integralFiniteAdeles_isOpen_and_isCompact : IsOpen {x : FiniteAdeleRing (𝓞 K) K | ∀ v, x v ∈ v.adicCompletionIntegers K} ∧
    IsCompact {x : FiniteAdeleRing (𝓞 K) K | ∀ v, x v ∈ v.adicCompletionIntegers K} := by
  constructor
  · exact RestrictedProduct.isOpen_forall_mem (R := fun v : HeightOneSpectrum (𝓞 K) => v.adicCompletion K)
      (A := fun v => (v.adicCompletionIntegers K : Set (v.adicCompletion K))) fun v => Valued.isOpen_valuationSubring _
  · have (v : HeightOneSpectrum (𝓞 K)) : CompactSpace (v.adicCompletionIntegers K : Set (v.adicCompletion K)) :=
      isCompact_iff_compactSpace.1 (int_compact v)
    have h := isCompact_range (RestrictedProduct.isEmbedding_structureMap
      (R := fun v : HeightOneSpectrum (𝓞 K) => v.adicCompletion K)
      (A := fun v => (v.adicCompletionIntegers K : Set (v.adicCompletion K))) (𝓕 := cofinite)).continuous
    rw [RestrictedProduct.range_structureMap] at h
    exact h

variable {N : Type} [Fintype N] [DecidableEq N] {A : Type} [CommRing A] [TopologicalSpace A] [IsTopologicalRing A]

theorem mat_pi (S : N → N → Set A) (ho : ∀ i j, IsOpen (S i j)) (hc : ∀ i j, IsCompact (S i j)) :
    IsOpen {m : Matrix N N A | ∀ i j, m i j ∈ S i j} ∧ IsCompact {m : Matrix N N A | ∀ i j, m i j ∈ S i j} := by
  refine ⟨?_, isCompact_pi_infinite fun i => isCompact_pi_infinite (hc i)⟩
  simp only [Set.setOf_forall]
  exact isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j =>
    (ho i j).preimage (continuous_id.matrix_elem i j)

variable {F : Type} [Field F] {Γ₀ : Type} [LinearOrderedCommGroupWithZero Γ₀] [Valued F Γ₀]

end ArtinGaloisProofs.LevelSubgroupCompactOpen
