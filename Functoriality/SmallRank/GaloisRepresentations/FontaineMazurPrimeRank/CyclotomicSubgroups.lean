import Functoriality.SmallRank.GaloisRepresentations.FontaineMazurPrimeRank.MetabelianGroupStep
import Functoriality.SmallRank.GaloisRepresentations.FontaineMazurPrimeRank.CyclicMatrices
import Functoriality.SmallRank.GaloisRepresentations.DworkResidualMatching.RationalPolarisation
import Functoriality.SmallRank.GaloisRepresentations.AutomorphyLifting.PrimeTrichotomy
import Functoriality.SmallRank.GaloisRepresentations.FontaineMazurPrimeRank.CurveStepStatement
section

open scoped Matrix Pointwise Classical commutatorElement
open CharactersWithLocalConditions AutomorphyLiftingStatement PolarisedDeformation

noncomputable section
namespace DworkFamily.F.Fr
open DworkFamily DworkFamily.F DworkFamily.R

lemma gal_cyc_of {N : ℕ} {g : G} (h : ∀ z : Qb, z ^ N = 1 → g z = z) : g ∈ Gal (cyc N) := by
  have hle : cyc N ≤ IntermediateField.fixedField (Subgroup.zpowers g) :=
    IntermediateField.adjoin_le_iff.2 fun z hz => by
      rw [SetLike.mem_coe, IntermediateField.mem_fixedField_iff]
      rintro _ ⟨k, rfl⟩
      have hz' : z ^ N = 1 := hz
      have : ∀ m : ℕ, (g ^ m) z = z := fun m => by
        induction m with
        | zero => rfl
        | succ m ih => rw [pow_succ', AlgEquiv.mul_apply, ih, h z hz']
      have hi : g⁻¹ z = z := by
        show g.symm z = z
        rw [AlgEquiv.symm_apply_eq]
        exact (h z hz').symm
      have ih : ∀ m : ℕ, (g⁻¹ ^ m) z = z := fun m => by
        induction m with
        | zero => rfl
        | succ m ih => rw [pow_succ', AlgEquiv.mul_apply, ih, hi]
      cases k with
      | ofNat m => simpa using this m
      | negSucc m => simpa [zpow_negSucc, ← inv_pow] using ih (m + 1)
  refine mem_Gal.2 fun x hx => ?_
  have := (IntermediateField.mem_fixedField_iff _ _).1 (hle hx) g (Subgroup.mem_zpowers g)
  exact this

lemma gal_cyc_root {N : ℕ} {g : G} (h : g ∈ Gal (cyc N)) {z : Qb} (hz : z ^ N = 1) : g z = z :=
  mem_Gal.1 h z (IntermediateField.subset_adjoin _ _ hz)

lemma comm_cyc {N : ℕ} {a b : G} {x y : ZMod N} (ha : ActsOnRootsOfUnityByPow N a x) (hb : ActsOnRootsOfUnityByPow N b y) : ⁅a, b⁆ ∈ Gal (cyc N) := by
  refine gal_cyc_of fun z hz => ?_
  have hc : ∀ w : Qb, w ^ N = 1 → a (b w) = b (a w) := fun w hw => by
    rw [hb w hw, ha w hw, map_pow, map_pow, ha w hw, hb w hw, ← pow_mul, ← pow_mul, mul_comm]
  have hw : ((b * a)⁻¹ z) ^ N = 1 := by rw [← map_pow, hz, map_one]
  have e : ⁅a, b⁆ = (a * b) * (b * a)⁻¹ := by rw [commutatorElement_def]; group
  rw [e, AlgEquiv.mul_apply, AlgEquiv.mul_apply, hc _ hw, ← AlgEquiv.mul_apply b a, ← AlgEquiv.mul_apply,
    mul_inv_cancel]
  rfl

end DworkFamily.F.Fr
end
end
