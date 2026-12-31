import Mathlib
import AnabelianGeometry.Foundations.LocalFields.Teichmuller.ResidueField

noncomputable section

namespace PadicSections
namespace G
namespace OmExR

open Polynomial

variable (p : ℕ) [Fact p.Prime]

omit [Fact p.Prime] in
theorem fin_pow (k : Type) [Field k] [Finite k] [CharP k p] (x : AlgebraicClosure k) :
    ∃ n, 1 ≤ n ∧ x ^ (p ^ n) = x := by
  have hx : IsIntegral k x := Algebra.IsIntegral.isIntegral x
  have : FiniteDimensional k (IntermediateField.adjoin k {x}) :=
    IntermediateField.adjoin.finiteDimensional hx
  have : Finite (IntermediateField.adjoin k {x}) := Module.finite_of_finite k
  let : Fintype (IntermediateField.adjoin k {x}) := Fintype.ofFinite _
  have : CharP (IntermediateField.adjoin k {x}) p :=
    charP_of_injective_algebraMap (algebraMap k _).injective p
  obtain ⟨n, -, hn⟩ := FiniteField.card (IntermediateField.adjoin k {x}) p
  refine ⟨n, n.pos, ?_⟩
  have h := FiniteField.pow_card
    (⟨x, IntermediateField.mem_adjoin_simple_self k x⟩ : IntermediateField.adjoin k {x})
  rw [hn] at h
  exact congrArg Subtype.val h

theorem good (n : ℕ) (hn : 1 ≤ n) : (((p ^ n - 1 : ℕ) : ℕ) : TeichmullerResidueField p) ≠ 0 := by
  rw [Nat.cast_sub (Nat.one_le_pow _ _ (Fact.out : p.Prime).pos), Nat.cast_pow, p_zero,
    zero_pow (by omega), zero_sub, neg_ne_zero]
  exact one_ne_zero

def emb (k : Type) [Field k] [Finite k] [CharP k p] : AlgebraicClosure k →+* TeichmullerResidueField p := by
  haveI : CharP (AlgebraicClosure k) p :=
    charP_of_injective_algebraMap (algebraMap k (AlgebraicClosure k)).injective p
  letI : Algebra (ZMod p) (AlgebraicClosure k) := ZMod.algebra _ p
  letI : Algebra (ZMod p) (TeichmullerResidueField p) := ZMod.algebra _ p
  haveI : IsAlgClosed (TeichmullerResidueField p) := isAlgClosed p
  haveI : Algebra.IsAlgebraic (ZMod p) (AlgebraicClosure k) := by
    refine ⟨fun x => ?_⟩
    obtain ⟨n, hn, hx⟩ := fin_pow p k x
    refine ⟨X ^ p ^ n - X, FiniteField.X_pow_card_pow_sub_X_ne_zero _ (by omega)
      (Fact.out : p.Prime).one_lt, ?_⟩
    simp [hx]
  exact (IsAlgClosed.lift : AlgebraicClosure k →ₐ[ZMod p] TeichmullerResidueField p).toRingHom

end OmExR
end G
end PadicSections

namespace PadicSections
namespace G
namespace OmExR

variable (p : ℕ) [Fact p.Prime]

local notation "res" => IsLocalRing.residue (OO p)

end OmExR
end G
end PadicSections
