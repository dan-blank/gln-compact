import Mathlib
import AnabelianGeometry.Foundations.FieldTheory.KummerRelation.Galois

namespace PadicSections
namespace G

open IntermediateField in
theorem exists_finrank_sup_eq_prime_pow {B L : Type} [Field B] [Field L] [Algebra B L] {l : ℕ} (hl : l.Prime)
    (E1 E2 : IntermediateField B L) [FiniteDimensional B E1] [FiniteDimensional B E2]
    [IsGalois B E2] {a b : ℕ} (h1 : Module.finrank B E1 = l ^ a)
    (h2 : Module.finrank B E2 = l ^ b) : ∃ c, Module.finrank B ↥(E1 ⊔ E2) = l ^ c := by
  let C : IntermediateField B L := E1 ⊔ E2
  let A' : IntermediateField B C := E2.restrict le_sup_right
  let B' : IntermediateField B C := E1.restrict le_sup_left
  have eA : E2 ≃ₐ[B] A' := restrictAlgEquiv le_sup_right
  have eB : E1 ≃ₐ[B] B' := restrictAlgEquiv le_sup_left
  have : IsGalois B A' := IsGalois.of_algEquiv eA
  have : FiniteDimensional B A' := LinearEquiv.finiteDimensional eA.toLinearEquiv
  have hsup : A' ⊔ B' = ⊤ := by
    rw [← lift_inj, lift_top, lift_sup, lift_restrict le_sup_left, lift_restrict le_sup_right,
      sup_comm]
  have : IsGalois B' C := IsGalois.sup_right A' B' hsup
  have : FiniteDimensional B C := by
    show FiniteDimensional B ↥(E1 ⊔ E2)
    infer_instance
  have : FiniteDimensional B' C := FiniteDimensional.right B B' C
  have hinj := restrictRestrictAlgEquivMapHom_injective A' B' hsup
  have hcard : Nat.card Gal(C/B') ∣ Nat.card Gal(A'/B) := by
    rw [Nat.card_congr (MonoidHom.ofInjective hinj).toEquiv]
    exact Subgroup.card_subgroup_dvd_card _
  rw [IsGalois.card_aut_eq_finrank, IsGalois.card_aut_eq_finrank,
    ← eA.toLinearEquiv.finrank_eq, h2] at hcard
  obtain ⟨d, -, hd⟩ := (Nat.dvd_prime_pow hl).1 hcard
  refine ⟨a + d, ?_⟩
  show Module.finrank B C = _
  have : Module.Free B' C := Module.Free.of_divisionRing _ _
  have : Module.Free B B' := Module.Free.of_divisionRing _ _
  rw [← Module.finrank_mul_finrank B B' C, ← eB.toLinearEquiv.finrank_eq, h1, hd, pow_add]

end G
end PadicSections
