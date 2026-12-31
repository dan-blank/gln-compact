import AnabelianGeometry.ProPGrothendieckConjecture.CuspidalExtensions.Curves.SystemsOfRoots
import AnabelianGeometry.ProPGrothendieckConjecture.CuspidalExtensions.Curves.ConstantExtension
import AnabelianGeometry.AbsoluteGrothendieckConjecture.FunctionFields.HyperellipticExamples.RationalFunctionFieldGenus

noncomputable section
namespace ProPGrothendieck.CuspidalExtension
open Multiplicative ProPGrothendieck.MeasureValuedCocycles AbsoluteGrothendieck.ResiduesAndForms.C.Res
open scoped IntermediateField
variable {p : ℕ} [Fact p.Prime]
theorem mc_chi {F k L Ω : Type} [Field F] [Field k] [Algebra F k] [CharZero k] [IsAlgClosed k] [Field L] [Field Ω] [Algebra L Ω] [IsAlgClosed Ω]
    (κ : k →+* Ω) (γ : Ω ≃ₐ[L] Ω) (τ : k ≃ₐ[F] k) (h : ∀ c, κ (τ c) = γ (κ c)) : cy p F k τ = cy p L Ω γ := by
  have hl0 : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  have : CharZero Ω := charZero_of_injective_ringHom κ.injective
  ext1
  rw [← PadicInt.ext_of_toZModPow]
  intro n
  have : NeZero (p ^ n) := ⟨pow_ne_zero n hl0⟩
  have : NeZero ((p ^ n : ℕ) : k) := ⟨Nat.cast_ne_zero.2 (pow_ne_zero n hl0)⟩
  obtain ⟨z, hz⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot k (p ^ n)
  apply ZMod.val_injective
  refine (hz.map_of_injective κ.injective).pow_inj (ZMod.val_lt _) (ZMod.val_lt _) ?_
  rw [← map_pow]
  exact (congrArg κ (cyclotomicCharacter.spec p (MulSemiringAction.toRingAut _ k τ) z hz.pow_eq_one).symm).trans ((h z).trans
    (cyclotomicCharacter.spec p (MulSemiringAction.toRingAut (Ω ≃ₐ[L] Ω) Ω γ) (κ z) (by rw [← map_pow, hz.pow_eq_one, map_one])))
theorem mc_gen {k : Type} [Field k] (S : Subfield (RatFunc k)) (h1 : RatFunc.X ∈ S) (h2 : ∀ c, algebraMap k _ c ∈ S) (z) : z ∈ S := by
  have : z ∈ k⟮(RatFunc.X : RatFunc k)⟯ := by rw [RatFunc.adjoin_X]; trivial
  refine (Subfield.closure_le.2 ?_ : Subfield.closure _ ≤ S) this
  rintro _ (⟨c, rfl⟩ | rfl)
  exacts [h2 c, h1]
end ProPGrothendieck.CuspidalExtension
