import Functoriality.SmallRank.LFunctions.Asai.Statement02
import Functoriality.SmallRank.Statements.Ramanujan.SymmetricExteriorSquareAsai
import Functoriality.SmallRank.AutomorphicForms.CuspFormVectors.FiniteVectors
import Functoriality.SmallRank.ClassFieldTheory.AlgebraicCharacters.Conductors
import Functoriality.SmallRank.AutomorphicForms.CMBaseChange.CyclicChains
import Functoriality.SmallRank.AutomorphicForms.RamanujanSelbergGL2.Temperedness
import Functoriality.SmallRank.GaloisRepresentations.WeilDeligne.CharacterDecomposition
section
open scoped Classical
noncomputable section
namespace CyclicBaseChange.A
namespace SymmSquareMultisetIdentities
theorem pc2 (x y z : ℂ) : Multiset.powersetCard 2 ({x, y, z} : Multiset ℂ) = {{y, z}, {x, z}, {x, y}} := by
  have hz : ({z} : Multiset ℂ) = z ::ₘ 0 := rfl
  simp only [Multiset.insert_eq_cons, hz]
  rw [Multiset.powersetCard_cons 1, Multiset.powersetCard_cons 1, Multiset.powersetCard_cons 0,
    Multiset.powersetCard_cons 1, Multiset.powersetCard_cons 0, Multiset.powersetCard_cons 0]
  have p1 : Multiset.powersetCard 1 (0 : Multiset ℂ) = 0 := rfl
  have p2 : Multiset.powersetCard 2 (0 : Multiset ℂ) = 0 := rfl
  simp [p1, p2]
  simp only [← Multiset.singleton_add]
  abel
theorem exteriorSquareProducts_triple (x y z : ℂ) : exteriorSquareProducts {x, y, z} = {y * z, x * z, x * y} := by
  rw [exteriorSquareProducts, pc2]
  simp
theorem tens_three {x y z : ℂ} (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0) :
    AutomorphicTensorProduct.tens {x, y, z} {x, y, z} = sym2 {x, y, z} + ({x, y, z} : Multiset ℂ).map fun w => ({x, y, z} : Multiset ℂ).prod * w⁻¹ := by
  have e1 : x * (y * z) * x⁻¹ = y * z := by field_simp
  have e2 : x * (y * z) * y⁻¹ = x * z := by field_simp
  have e3 : x * (y * z) * z⁻¹ = x * y := by field_simp
  have c1 : y * x = x * y := mul_comm _ _
  have c2 : z * x = x * z := mul_comm _ _
  have c3 : z * y = y * z := mul_comm _ _
  rw [sym2, exteriorSquareProducts_triple]
  simp only [AutomorphicTensorProduct.tens, Multiset.insert_eq_cons, Multiset.map_cons, Multiset.prod_cons, Multiset.prod_singleton,
    Multiset.cons_bind, Multiset.singleton_bind, Multiset.map_singleton, e1, e2, e3, c1, c2, c3, sq]
  simp only [← Multiset.singleton_add, Multiset.add_assoc]
  abel
theorem tens_self_eq_symmetricSquareProducts_add {a : Multiset ℂ} (hc : Multiset.card a = 3) (h0 : ∀ x ∈ a, x ≠ 0) :
    AutomorphicTensorProduct.tens a a = sym2 a + a.map fun w => a.prod * w⁻¹ := by
  obtain ⟨x, y, z, rfl⟩ := Multiset.card_eq_three.1 hc
  exact tens_three (h0 x (by simp)) (h0 y (by simp)) (h0 z (by simp))
theorem sym_of {a b : Multiset ℂ} (hc : Multiset.card a = 3) (h0 : ∀ x ∈ a, x ≠ 0)
    (h : b + (a.map fun w => a.prod * w⁻¹) = AutomorphicTensorProduct.tens a a) : b = sym2 a := by
  rw [tens_self_eq_symmetricSquareProducts_add hc h0] at h
  exact add_right_cancel h
end SymmSquareMultisetIdentities
end CyclicBaseChange.A
end
end
