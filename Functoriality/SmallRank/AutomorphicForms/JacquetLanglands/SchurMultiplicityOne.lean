import Mathlib
import Functoriality.SmallRank.Statements.JacquetLanglands.IndependentRestatement
import Functoriality.SmallRank.Statements.JacquetLanglands.ParallelWeightTwo
import Functoriality.SmallRank.AutomorphicForms.RamanujanSelbergGL2.Converse
import Functoriality.SmallRank.AutomorphicForms.RamanujanSelbergGL2.StatementComparison
import Functoriality.SmallRank.AutomorphicForms.AdelicDefinitionsGL2.Main
import Functoriality.SmallRank.Statements.JacquetLanglands.Correspondence
section
open Representation
noncomputable section
namespace QuaternionJacquetLanglands.SchurMultiplicityOne
section fourier
variable {Z X : Type} [CommGroup Z] [AddCommGroup X] [Module ℂ X]
theorem fourier (act : Z →* Module.End ℂ X) (H : Subgroup Z) [Finite (Z ⧸ H)] (x : X) (hH : ∀ h ∈ H, act h x = x)
    (W : Submodule ℂ X) (hx : x ∈ W) (hW : ∀ z, ∀ y ∈ W, act z y ∈ W) :
    ∃ (I : Type) (_ : Fintype I) (y : I → X), x = ∑ i, y i ∧ ∀ i, y i ∈ W ∧ ∀ z, ∃ c : ℂ, act z (y i) = c • y i := by
  classical
  let A := Additive (Z ⧸ H)
  have : Fintype A := Fintype.ofFinite A
  let q : Z → A := fun z => Additive.ofMul (z : Z ⧸ H)
  have qm (a b) : q (a * b) = q a + q b := rfl
  let o : A → Z := fun a => Quotient.out (Additive.toMul a)
  have qo (a) : q (o a) = a := by
    show Additive.ofMul (((Quotient.out (Additive.toMul a)) : Z) : Z ⧸ H) = a
    rw [QuotientGroup.out_eq']; rfl
  have eq (a b) (h : q a = q b) : act a x = act b x := by
    have h2 : a⁻¹ * b ∈ H := QuotientGroup.eq.1 (Additive.ofMul.injective h)
    calc act a x = act a (act (a⁻¹ * b) x) := by rw [hH _ h2]
      _ = act (a * (a⁻¹ * b)) x := by rw [map_mul act a]; rfl
      _ = act b x := by simp
  let t : A → X := fun a => act (o a) x
  have tz (z a) : act z (t a) = t (q z + a) := by
    show (act z) (act (o a) x) = _
    rw [← Module.End.mul_apply, ← map_mul]
    exact eq _ _ (by rw [qm, qo, qo])
  have c0 : (Fintype.card A : ℂ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  let y : AddChar A ℂ → X := fun ψ => (Fintype.card A : ℂ)⁻¹ • ∑ a, ψ (-a) • t a
  refine ⟨AddChar A ℂ, inferInstance, y, ?_, fun ψ => ⟨?_, fun z => ⟨ψ (q z), ?_⟩⟩⟩
  · have : ∑ ψ, y ψ = (Fintype.card A : ℂ)⁻¹ • ∑ a, (∑ ψ : AddChar A ℂ, ψ (-a)) • t a := by
      simp only [y, ← Finset.smul_sum, Finset.sum_smul]
      rw [Finset.sum_comm]
    rw [this]
    simp only [AddChar.sum_apply_eq_ite, neg_eq_zero, ite_smul, zero_smul]
    rw [Finset.sum_eq_single 0 (fun b _ hb => by simp [hb]) (by simp), if_pos rfl, smul_smul, inv_mul_cancel₀ c0, one_smul]
    show x = act (o 0) x
    exact (eq _ 1 (by rw [qo])).symm ▸ (by simp)
  · exact W.smul_mem _ (W.sum_mem fun a _ => W.smul_mem _ (hW _ _ hx))
  · show act z ((Fintype.card A : ℂ)⁻¹ • ∑ a, ψ (-a) • t a) = ψ (q z) • ((Fintype.card A : ℂ)⁻¹ • ∑ a, ψ (-a) • t a)
    rw [map_smul, map_sum, smul_comm, Finset.smul_sum (r := ψ (q z))]
    congr 1
    refine Fintype.sum_equiv (Equiv.addLeft (q z)) _ _ fun a => ?_
    simp only [map_smul, tz, Equiv.coe_addLeft, smul_smul]
    congr 1
    rw [← AddChar.map_add_eq_mul]
    congr 1
    abel
end fourier
end QuaternionJacquetLanglands.SchurMultiplicityOne
end
end
