import AnabelianGeometry.Foundations.Curves.FieldMap.Statement
import AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.BasicProperties
import AnabelianGeometry.Foundations.CurvesGoodReduction.ConstantExtension.DescentLemmas

namespace PadicSections
namespace G

open PadicSections.B

section
variable {K F : Type} [Field K] [Field F] [Algebra K F]

theorem isDivOf_mul_add₇ {f g : F} {D E : HDiv K F} (hf : IsDivOf K F f D) (hg : IsDivOf K F g E) :
    IsDivOf K F (f * g) (D + E) := by
  intro V t ht
  rw [map_mul, hf V t ht, hg V t ht, Finsupp.add_apply, zpow_add₀ (Voc_unif_ne_zero V ht)]

theorem isDivOf_inv₄ {f : F} {D : HDiv K F} (hf : IsDivOf K F f D) : IsDivOf K F f⁻¹ (-D) := by
  intro V t ht
  rw [map_inv₀, hf V t ht, Finsupp.neg_apply, zpow_neg]

theorem isDivOf_pow_nsmul₅ {f : F} {D : HDiv K F} (hf : IsDivOf K F f D) (n : ℕ) :
    IsDivOf K F (f ^ n) (n • D) := by
  intro V t ht
  rw [map_pow, hf V t ht, Finsupp.smul_apply, ← zpow_natCast, ← zpow_mul, nsmul_eq_mul, mul_comm]

theorem eq_of_isDivOf_of_isDivOf (hU : ∀ V : HPlace K F, ∃ t, IsUnif V t) {f : F} {D D' : HDiv K F}
    (h1 : IsDivOf K F f D) (h2 : IsDivOf K F f D') : D = D' := by
  ext V
  obtain ⟨t, ht⟩ := hU V
  exact (zpow_right_strictAnti₀ (zero_lt_iff.2 (Voc_unif_ne_zero V ht)) ht.1).injective
    ((h1 V t ht).symm.trans (h2 V t ht))

end

structure FunctionFieldDivisorFacts (K F : Type) [Field K] [Field F] [Algebra K F] : Prop where
  unif : ∀ V : HPlace K F, ∃ t, IsUnif V t
  ne : Nonempty (HPlace K F)
  ex : ∀ f : F, f ≠ 0 → ∃ D, IsDivOf K F f D
  cst : ∀ f : F, IsDivOf K F f 0 → ∃ c : K, f = algebraMap K F c

theorem functionFieldDivisorFacts_of {K F : Type} [Field K] [Field F] [Algebra K F] [IsAlgClosed K]
    (hF : IsFunField K F) : FunctionFieldDivisorFacts K F := by
  obtain ⟨-, hU, hD, hL, hinf, -, -⟩ := PadicSections.V.CBaseT_base K F hF
  exact ⟨hU, @Infinite.nonempty _ hinf, hD, fun f hf => PadicSections.V.exists_eq_const_of_isDivOf_zero hL hf⟩

end G
end PadicSections
