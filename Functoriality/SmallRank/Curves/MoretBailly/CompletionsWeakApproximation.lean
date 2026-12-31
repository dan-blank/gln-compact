import Mathlib
import Functoriality.SmallRank.GaloisRepresentations.AutomorphyLifting.DoubleCosetCount
import Functoriality.SmallRank.Statements.MoretBailly.TotallySplit
import Functoriality.SmallRank.EllipticCurves.TwistedModularCurve.Defs
import Functoriality.SmallRank.Curves.MoretBailly.ZerosOfCombinations
import Functoriality.SmallRank.EllipticCurves.TwistedModularCurve.GeometricMonodromy
section
namespace MoretBaillyTheory.CompletionsWeakApproximation

structure BundledCompletion (K : Type) [Field K] where
  carrier : Type
  [nf : NontriviallyNormedField carrier]
  [pr : ProperSpace carrier]
  [al : Algebra K carrier]

attribute [instance] BundledCompletion.nf BundledCompletion.pr BundledCompletion.al

variable {K : Type} [Field K]

end MoretBaillyTheory.CompletionsWeakApproximation
end
section
open NumberField IsDedekindDomain
open scoped Pointwise
namespace MoretBaillyTheory.CompletionsWeakApproximation
variable {K : Type} [Field K] [NumberField K] {K' : Type} [Field K'] [NumberField K']
  [Algebra K K'] [IsGalois K K']

theorem val_le_one (v : HeightOneSpectrum (𝓞 K)) (σ : K' →ₐ[K] v.adicCompletion K) (x : 𝓞 K') :
    Valued.v (σ x) ≤ 1 := by
  have hx : IsIntegral ℤ (σ (x : K')) := (x.isIntegral_coe).map (σ.restrictScalars ℤ)
  have h2 : IsIntegral (Valued.v : Valuation (v.adicCompletion K) _).integer (σ x) := hx.tower_top
  exact (Valuation.integer.integers _).mem_of_integral h2

noncomputable def primeOf (v : HeightOneSpectrum (𝓞 K)) (σ : K' →ₐ[K] v.adicCompletion K) :
    Ideal (𝓞 K') :=
  Ideal.comap ((σ.toRingHom.comp (algebraMap (𝓞 K') K')).codRestrict (v.adicCompletionIntegers K)
    (fun x => (HeightOneSpectrum.mem_adicCompletionIntegers _ _ _).2 (val_le_one v σ x)))
    (IsLocalRing.maximalIdeal _)

instance (v : HeightOneSpectrum (𝓞 K)) (σ : K' →ₐ[K] v.adicCompletion K) :
    (primeOf v σ).IsPrime := by
  rw [primeOf]; infer_instance

end MoretBaillyTheory.CompletionsWeakApproximation
end
