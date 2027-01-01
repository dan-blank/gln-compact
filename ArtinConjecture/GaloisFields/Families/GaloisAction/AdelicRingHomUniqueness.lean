import Mathlib
set_option autoImplicit false
open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum Filter Topology
open scoped Classical RestrictedProduct
noncomputable section
namespace ArtinGaloisProofs.FactorPermutationIntertwines
variable {R : Type*} [CommRing R] [IsDedekindDomain R] {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]

def singleRestrictedProduct (w : HeightOneSpectrum R) (y : w.adicCompletion K) :
    Πʳ v : HeightOneSpectrum R, [v.adicCompletion K, v.adicCompletionIntegers K]_[𝓟 {w}ᶜ] :=
  ⟨Pi.single (M := fun v : HeightOneSpectrum R => v.adicCompletion K) w y, by
    rw [eventually_principal]
    intro v hv
    have hv' : v ≠ w := hv
    show Pi.single (M := fun v : HeightOneSpectrum R => v.adicCompletion K) w y v ∈ v.adicCompletionIntegers K
    rw [Pi.single_eq_of_ne hv']
    exact (v.adicCompletionIntegers K).zero_mem⟩

lemma cof_le (w : HeightOneSpectrum R) : (cofinite : Filter (HeightOneSpectrum R)) ≤ 𝓟 {w}ᶜ :=
  le_principal_iff.mpr (Set.Finite.compl_mem_cofinite (Set.finite_singleton w))

def singleTerm₂ (w : HeightOneSpectrum R) (y : w.adicCompletion K) : FiniteAdeleRing R K :=
  RestrictedProduct.inclusion _ _ (cof_le w) (singleRestrictedProduct w y)

lemma continuous_adeleSingle (w : HeightOneSpectrum R) : Continuous (singleTerm₂ (K := K) w) := by
  have h1 : Continuous (singleRestrictedProduct (K := K) w) := by
    rw [RestrictedProduct.continuous_rng_of_principal]
    exact continuous_single (A := fun v : HeightOneSpectrum R => v.adicCompletion K) w
  exact (RestrictedProduct.continuous_inclusion (cof_le w)).comp h1

def emP (S : Finset (HeightOneSpectrum R)) :
    Πʳ v : HeightOneSpectrum R, [v.adicCompletion K, v.adicCompletionIntegers K]_[𝓟 Set.univ] :=
  ⟨fun v => if v ∈ S then 1 else 0, by
    rw [eventually_principal]
    intro v _
    show (if v ∈ S then 1 else 0 : v.adicCompletion K) ∈ v.adicCompletionIntegers K
    split_ifs
    · exact (v.adicCompletionIntegers K).one_mem
    · exact (v.adicCompletionIntegers K).zero_mem⟩

def em (S : Finset (HeightOneSpectrum R)) : FiniteAdeleRing R K :=
  RestrictedProduct.inclusion _ _ (le_principal_iff.mpr univ_mem) (emP S)

variable {L : Type*} [NormedField L] [IsUltrametricDist L]

end ArtinGaloisProofs.FactorPermutationIntertwines
