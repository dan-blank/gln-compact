import ArtinConjecture.GaloisFields.Statements.CuspidalCohomology.Basic
import Reciprocity.RegularWeight.AutomorphicForms.GeneralLinearCohomology.Statements
import Functoriality.SmallRank.LFunctions.TensorProduct.ArchimedeanFactor
import Functoriality.SmallRank.LFunctions.EulerProductComparison.OneField
import Functoriality.SmallRank.LFunctions.RankinSelbergData.NonvanishingRightOfHalf
import Functoriality.SmallRank.AutomorphicForms.WeakLifts.SatakeParameters
import Functoriality.SmallRank.AutomorphicForms.CuspFormVectors.FiniteVectors
import Functoriality.SmallRank.PadicGroups.JacquetExponents.PolynomialRoots
import Functoriality.SmallRank.Assembly.CuspForms.VectorForm
import Functoriality.SmallRank.AutomorphicForms.CuspidalBasics.DualConjugateTwist
set_option autoImplicit false
set_option maxHeartbeats 800000
open scoped NumberField Matrix Classical Kronecker
open NumberField Matrix
open ArithmeticGroupCohomology (GLq)
open AutomorphicCohomology (matRep)
noncomputable section
namespace ArtinGaloisProofs.l1a
open AutomorphicCohomology.TensorUniformDenominator
variable {E : CharactersWithLocalConditions.Fld} [NumberField E] [IsTotallyComplex E] {N : ℕ}
theorem eq_esymm {a b : Multiset ℂ} {n : ℕ} (ha : a.card = n) (hb : b.card = n)
    (h : ∀ k ∈ Finset.Icc 1 n, a.esymm k = b.esymm k) : a = b := by
  have e : (a.map fun t => Polynomial.X + Polynomial.C t).prod = (b.map fun t => Polynomial.X + Polynomial.C t).prod := by
    rw [Multiset.prod_X_add_C_eq_sum_esymm, Multiset.prod_X_add_C_eq_sum_esymm, ha, hb]
    refine Finset.sum_congr rfl fun j hj => ?_
    rcases Nat.eq_zero_or_pos j with rfl | h0
    · simp [Multiset.esymm]
    · rw [h j (Finset.mem_Icc.2 ⟨h0, by have := Finset.mem_range.1 hj; omega⟩)]
  have neg : ∀ c : Multiset ℂ, (c.map fun t => Polynomial.X + Polynomial.C t).prod.roots = c.map Neg.neg := fun c => by
    rw [show (c.map fun t => Polynomial.X + Polynomial.C t) = (c.map Neg.neg).map (fun t => Polynomial.X - Polynomial.C t) by
      rw [Multiset.map_map]; simp [Function.comp_def]]
    exact Polynomial.roots_multiset_prod_X_sub_C _
  have := congrArg Polynomial.roots e
  rw [neg, neg] at this
  exact Multiset.map_injective neg_injective this
theorem card_satake_eq_rank (B : AutomorphicTensorProduct.Isob E) {v : AutomorphicTensorProduct.Pl E} (h : AutomorphicTensorProduct.SphI B v) : (AutomorphicTensorProduct.satI B v).card = AutomorphicTensorProduct.rank B := by
  rw [AutomorphicTensorProduct.satI, Multiset.card_bind, AutomorphicTensorProduct.rank]
  congr 1
  exact Multiset.map_congr rfl fun π hπ => BaseChangeAndInduction.sat_card BaseChangeAndInduction.Main.glob π.f π.2 (h π hπ)
end ArtinGaloisProofs.l1a
