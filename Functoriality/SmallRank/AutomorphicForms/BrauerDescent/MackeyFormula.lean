import Functoriality.SmallRank.AutomorphicForms.SymmetricPowerDeduction.GaloisBrauerInduction
import Functoriality.SmallRank.AutomorphicForms.BrauerDescent.GaloisStepData
import Functoriality.SmallRank.AutomorphicForms.SolubleTransfers.SymmetricPowerInduction
import Functoriality.SmallRank.GaloisRepresentations.Basics.WeilDelignePurity
import Functoriality.SmallRank.GaloisRepresentations.LocalLiftingRings.AnalyticCurves
import Functoriality.SmallRank.GaloisRepresentations.TensorProductLifting.KroneckerProduct
import Functoriality.SmallRank.GaloisRepresentations.FontaineMazurPrimeRank.GaloisStepData
import Functoriality.SmallRank.GaloisRepresentations.AttachedRepresentations.Frobenius
section

open NumberField Filter
open scoped Classical Pointwise
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace DworkFamily.BrauerCharacterPairing
open AutomorphicRepresentationsGL hiding WBC
open PolarisedDeformation WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicTensorProduct BaseChangeAndInduction SolubleTowers SolubleTowers.InductionMatching

variable {k K : Fld} [NumberField k] [NumberField K]

lemma placeUnder_refl (h : k ≤ k) (w : AutomorphicTensorProduct.Pl k) : und h w = w := by
  have e := PolarisedDeformation.ka.under_place_point h (ptV k w).P (ptV k w).max
  rw [PolarisedDeformation.ka.place_point_of_place] at e
  exact e

lemma fd_refl (h : k ≤ k) (w : AutomorphicTensorProduct.Pl k) : AutomorphicTensorProduct.fd h w = 1 := by
  rw [AutomorphicTensorProduct.fd, placeUnder_refl]
  have h0 : Ideal.absNorm w.asIdeal ≠ 0 := fun e => w.ne_bot (Ideal.absNorm_eq_zero_iff.1 e)
  have h1 : Ideal.absNorm w.asIdeal ≠ 1 := fun e => w.isPrime.ne_top (Ideal.absNorm_eq_one_iff.1 e)
  have hb : 1 < Ideal.absNorm w.asIdeal := by omega
  simpa using Nat.log_pow hb 1

lemma placesOver_refl (h : k ≤ k) (v : AutomorphicTensorProduct.Pl k) : BaseChangeAndInduction.ov h v = {v} := by
  ext w
  rw [BaseChangeAndInduction.mem_placesOver₆, placeUnder_refl, Finset.mem_singleton]

lemma eulerPoly_add₂ (s t : Multiset ℂ) : eulerPolynomial₂ (s + t) = eulerPolynomial₂ s * eulerPolynomial₂ t := by simp [eulerPolynomial₂, Multiset.map_add]

lemma tens_add_left (s s' t : Multiset ℂ) : tens (s + s') t = tens s t + tens s' t := by simp [tens, Multiset.add_bind]

lemma tens_add_right (s t t' : Multiset ℂ) : tens s (t + t') = tens s t + tens s t' := by
  simp [tens, Multiset.map_add, Multiset.bind_add]

lemma eul_bind_r {β : Type} (s : Multiset ℂ) (B : Multiset β) (g : β → Multiset ℂ) :
    eulerPolynomial₂ (tens s (B.bind g)) = (B.map fun y => eulerPolynomial₂ (tens s (g y))).prod := by
  induction B using Multiset.induction_on with
  | empty => simp [tens, eulerPolynomial₂]
  | cons b B ih => rw [Multiset.cons_bind, tens_add_right, eulerPoly_add₂, ih, Multiset.map_cons, Multiset.prod_cons]

lemma eul_bind {α β : Type} (A : Multiset α) (B : Multiset β) (f : α → Multiset ℂ) (g : β → Multiset ℂ) :
    eulerPolynomial₂ (tens (A.bind f) (B.bind g)) = (A.map fun x => (B.map fun y => eulerPolynomial₂ (tens (f x) (g y))).prod).prod := by
  induction A using Multiset.induction_on with
  | empty => simp [tens, eulerPolynomial₂]
  | cons a A ih => rw [Multiset.cons_bind, tens_add_left, eulerPoly_add₂, ih, Multiset.map_cons, Multiset.prod_cons, eul_bind_r]

lemma prod_toType {α : Type} (A : Multiset α) (F : α → Polynomial ℂ) : ∏ u : A.ToType, F u.1 = (A.map F).prod := by
  have := congrArg (fun m => (m.map F).prod) (Multiset.map_univ_coe A)
  simp only [Multiset.map_map, Function.comp_def] at this
  exact this

def pr0 (x y : CF k) (ux : x.f.Unitary) (uy : y.f.Unitary) : BaseChangeAndInduction.UnitaryCuspFormPair k := ⟨k, le_rfl, x, y, ux, uy⟩

lemma eulerFactor_pair_eq_eulerPoly_tens (x y : CF k) (ux : x.f.Unitary) (uy : y.f.Unitary) (v : AutomorphicTensorProduct.Pl k) :
    (pr0 x y ux uy).eul v = eulerPolynomial₂ (tens (sat (x.f.loc v)) (sat (y.f.loc v))) := by
  show ∏ w ∈ BaseChangeAndInduction.ov (le_refl k) v, _ = _
  rw [placesOver_refl, Finset.prod_singleton, fd_refl, Polynomial.expand_one]
  rfl

lemma eul_all (A B : Isob k) (uA : AutomorphicTensorProduct.Unit A) (uB : AutomorphicTensorProduct.Unit B) (v : AutomorphicTensorProduct.Pl k) :
    ∏ u : A.ToType × B.ToType, (pr0 u.1.1 u.2.1 (uA _ (Multiset.coe_mem)) (uB _ (Multiset.coe_mem))).eul v =
      eulerPolynomial₂ (tens (satI A v) (satI B v)) := by
  simp only [eulerFactor_pair_eq_eulerPoly_tens]
  rw [satI, satI, eul_bind, Fintype.prod_prod_type, ← prod_toType]
  refine Finset.prod_congr rfl fun a _ => ?_
  rw [← prod_toType]
end DworkFamily.BrauerCharacterPairing
end
end
