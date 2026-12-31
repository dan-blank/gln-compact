import Functoriality.SmallRank.GaloisRepresentations.ResidualMatchingAllRanks.Hypotheses
import Functoriality.SmallRank.GaloisRepresentations.DeterminantClassesAllRanks.GaussSums
import Functoriality.SmallRank.GaloisRepresentations.DworkMonodromyAllRanks.GeometricElements
import Functoriality.SmallRank.GaloisRepresentations.DeterminantClasses.RationalStructure

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial

noncomputable section
namespace DworkFamily.ResidualMatchingAllRanks.FamilyDetClassAnyRank
open PolarisedDeformation DworkFamily DworkFamily.F DworkFamily.M DworkFamily.Q DworkFamily.Q.FamilyRationalStructure

section fam
variable {N n u p : ℕ} [Fact p.Prime] {j : Qb →+* Ql p} {J : Jac p j} (F : Fam N n u p j J)

lemma det_reduction_V0_eq_one (P : IsDworkParameterAnyRank N n u) {z : Qb} (hz : z ^ N = 1) : (rd (F.V0 1 z)).val.det = 1 := by
  obtain ⟨e, he, hv⟩ := F.v0z
  have hN : NeZero N := ⟨by have := P.three; omega⟩
  have hsum : ∑ i : Fin n, (u : ZMod N) ^ i.val = 0 := by
    have h1 : IsUnit ((1 : ZMod N) - (u : ZMod N)) := P.unit1
    have h2 := mul_neg_geom_sum (u : ZMod N) n
    have h3 : (u : ZMod N) ^ n = 1 := by
      have := pow_orderOf_eq_one (u : ZMod N)
      rwa [P.ord] at this
    rw [h3, sub_self] at h2
    rw [Fin.sum_univ_eq_sum_range (fun i => (u : ZMod N) ^ i) n]
    exact (h1.mul_right_eq_zero).1 h2
  have hd : N ∣ ∑ i : Fin n, (e * (u : ZMod N) ^ i.val).val := by
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sum]
    simp only [ZMod.natCast_val, ZMod.cast_id', id]
    rw [← Finset.mul_sum, hsum, mul_zero]
  have h1 : (gn (F.V0 1 z)).val.det = 1 := by
    rw [hv z hz, Matrix.det_diagonal, Finset.prod_pow_eq_pow_sum]
    obtain ⟨m, hm⟩ := hd
    rw [hm, pow_mul, ← map_pow, hz, map_one, one_pow]
  have h2 : algebraMap (Ol p) (Ql p) (F.V0 1 z).val.det = 1 := by
    rw [← h1]
    exact RingHom.map_det _ _
  have h3 : (F.V0 1 z).val.det = 1 := by
    apply Subtype.ext
    exact h2
  show (Matrix.GeneralLinearGroup.map (IsLocalRing.residue (Ol p)) (F.V0 1 z)).val.det = 1
  have : (Matrix.GeneralLinearGroup.map (IsLocalRing.residue (Ol p)) (F.V0 1 z)).val.det =
      IsLocalRing.residue (Ol p) (F.V0 1 z).val.det := (RingHom.map_det _ _).symm
  rw [this, h3, map_one]

end fam

end DworkFamily.ResidualMatchingAllRanks.FamilyDetClassAnyRank
