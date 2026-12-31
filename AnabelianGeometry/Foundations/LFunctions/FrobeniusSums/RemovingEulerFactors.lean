import AnabelianGeometry.Foundations.LFunctions.Duality.Part01
import AnabelianGeometry.Foundations.LFunctions.RankOneTwists.CoverConductors
noncomputable section
open Classical Polynomial
namespace PadicSections.G.FunctionFieldLanglands.ProductFormulaTraceTheory.RemovingEulerFactors
open HE HR CosetSums LocalFrobenius BrauerInductionTensorProduct TwistingFormula CoverConductors FunctionFieldLFunctionRoots FunctionFieldLFunctionRoots₂
variable {l p : ℕ} [Fact l.Prime] {K ka' K' : Type} [Field K] [Field ka'] [Field K'] [Algebra ka' K'] {H : Subgroup (GK K)} {χ : GK K → PadicAlgClosure₃ l}
  {j : Cl K' ≃+* Cl K} {i : GK K' ≃ₜ* H} {r : ℕ} {b : B.HPlace ka' K' ≃ {o : PlaceOrbitQuotient H // o.out ≠ ⊤}} {pi : B.HPlace ka' K' → K'ˣ}
  {M T : Finset (B.HPlace ka' K')} {ch : Ide ka' K' →* (PadicAlgClosure₃ l)ˣ} {Z : ValuationSubringSet K}
theorem lift {J} (h : IsOpenKernelRepresentation H J (o1 χ)) : ∃ μ : GK K → PadicAlgClosureIntegers₅ l, IsOpenKernelRepresentation H J (o1 μ) ∧ ∀ g ∈ H, up _ μ g = χ g := by
  obtain ⟨a, a0, ha⟩ := ord h
  choose! μ e using fun g (hg : g ∈ H) => show ∃ z : PadicAlgClosureIntegers₅ l, z.1 = χ g from
    ⟨⟨χ g, IsIntegral.of_pow (Nat.pos_of_ne_zero a0) (ha g hg ▸ isIntegral_one)⟩, rfl⟩
  have m := isMultiplicativeOn_rankOne_iff.1 h.1
  obtain ⟨N, n1, n2, -, n3, n4⟩ := ker h
  exact ⟨μ, isOpenKernelRepresentation_of_trivial_on ⟨isMultiplicativeOn_rankOne_iff.2 ⟨Subtype.ext ((e _ H.one_mem).trans m.1), fun x a y b => Subtype.ext (by
    rw [e _ (H.mul_mem a b), m.2 x a y b, ← e x a, ← e y b]; rfl)⟩, fun g hg => o1_one.2 (Subtype.ext ((e g (n2 hg)).trans (o1_one.1 (n3.2 g hg))))⟩
    n2 n1 fun g a b => n4 g a (h.2.2 g a b), e⟩
variable (b) in
theorem fa {A : Type} [AddCommMonoid A] (G : PlaceOrbitQuotient H → A) (h : ∀ o : PlaceOrbitQuotient H, o.out = ⊤ → G o = 0) : ∑ᶠ o, G o = ∑ᶠ x, G (b x).1 := by
  rw [finsum_comp_equiv b (f := fun y => G y.1), finsum_subtype_eq_finsum_cond]
  exact finsum_congr fun o => by by_cases e : o.out = ⊤ <;> simp [e, h]
variable (D : CoverFieldWithUniformizers l p H j i r b pi)
include D
end PadicSections.G.FunctionFieldLanglands.ProductFormulaTraceTheory.RemovingEulerFactors
