import Functoriality.SmallRank.GaloisRepresentations.SerreFontaineMazur.Defs
import Functoriality.SmallRank.EllipticCurves.TwistedModularCurve.Completions
import Functoriality.SmallRank.EllipticCurves.TwistedModularCurve.GenericCurve
import Functoriality.SmallRank.GaloisRepresentations.AutomorphyLifting.SplitPrimes
section
open CharactersWithLocalConditions AutomorphyLiftingStatement Polynomial WeierstrassCurve IsLocalRing
open EllipticTateModule (IsValuationRingOf IsIntegralUnitDiscriminant)
open scoped Classical
noncomputable section
namespace TotallyRealModularity.P.T

lemma unram_cyc' {p n : ℕ} (hn : 0 < n) (h : Nat.Coprime p n) : UnramIn p (cyc n) :=
  fun P hP hpP g hg => mem_Gal_cyc.2 fun z hz => by
    let y : Zb := ⟨z, IsIntegral.of_pow hn (hz ▸ isIntegral_one)⟩
    have hnP : (n : Zb) ∉ P := fun c => by
      obtain ⟨a, b, e⟩ := Nat.Coprime.cast (R := Zb) h
      exact hP.ne_top ((Ideal.eq_top_iff_one _).2 (e ▸ P.add_mem (P.mul_mem_left _ hpP) (P.mul_mem_left _ c)))
    exact congrArg (fun x : Zb => (x : Qb)) (inertia_smul_rootOfUnity₃ (z := y) hnP (NumberField.RingOfIntegers.ext hz) hg)

end TotallyRealModularity.P.T
end
end
