import Functoriality.SmallRank.GaloisRepresentations.PotentialAutomorphy.DicksonUnipotent
import Functoriality.SmallRank.GaloisRepresentations.FontaineMazurGL2.PrimeFieldRepresentation
import Functoriality.SmallRank.GaloisRepresentations.SerreFontaineMazur.PotentialModularity
import Functoriality.SmallRank.GaloisRepresentations.TensorProductLifting.IrreducibleFactors
import Functoriality.SmallRank.HeckeAlgebras.Congruences.InducedPrime
import Functoriality.SmallRank.Assembly.GaloisComparison.CoefficientFields
import Functoriality.SmallRank.GaloisRepresentations.DeterminantClasses.CurveStepStatement
import Functoriality.SmallRank.AutomorphicForms.DworkAutomorphy.ImageOfTwist
import Functoriality.SmallRank.GaloisRepresentations.FontaineMazurPrimeRank.QuadraticStep
import Functoriality.SmallRank.GaloisRepresentations.HarrisTrick.InducedExistence
import Functoriality.SmallRank.GaloisRepresentations.FontaineMazurCompatibleSystems.Hypotheses
section
open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open EllipticTateModule (IsOpenKernelHom IsComplexConjugation₄ IsValuationRingOf SplC)
open DworkFamily (K0 Jac ActsOnRootsOfUnityByPow)
open DworkFamily.M (HasFrobeniusFixedEntries)
noncomputable section
namespace TotallyRealModularity.D.p

variable {N : ℕ}
theorem cyc_ab (h0 : 0 < N) (a b : G) : a * b * a⁻¹ * b⁻¹ ∈ Gal (cyc N) := by
  have : NeZero N := ⟨by omega⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot Qb N
  have k : ∀ g : G, ∃ i, ∀ z : Qb, z ^ N = 1 → g z = z ^ i := fun g => by
    obtain ⟨i, -, e⟩ := hζ.eq_pow_of_pow_eq_one (ξ := g ζ) (by rw [← map_pow, hζ.pow_eq_one, map_one])
    refine ⟨i, fun z hz => ?_⟩
    obtain ⟨m, -, rfl⟩ := hζ.eq_pow_of_pow_eq_one hz
    rw [map_pow, ← e, ← pow_mul, ← pow_mul, mul_comm]
  obtain ⟨i, hi⟩ := k a
  obtain ⟨j, hj⟩ := k b
  refine mem_Gal_cyc.2 fun z hz => ?_
  have y : (a⁻¹ (b⁻¹ z)) ^ N = 1 := by rw [← map_pow, ← map_pow, hz, map_one, map_one]
  have e : a (b (a⁻¹ (b⁻¹ z))) = b (a (a⁻¹ (b⁻¹ z))) := by
    rw [hj _ y, hi _ y, map_pow, map_pow, hj _ y, hi _ y, ← pow_mul, ← pow_mul, mul_comm]
  simp only [AlgEquiv.mul_apply]
  rw [e]; simp

end TotallyRealModularity.D.p
end
end
