import AnabelianGeometry.ProPGrothendieckConjecture.MarkedLine.CrossRatios

noncomputable section
namespace ProPGrothendieck.MarkedLine
open IntermediateField Filter
theorem charZero_and_subPadic_of_finiteDimensional (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [Algebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K] : CharZero K ∧ IsSubPadic p K :=
  ⟨charZero_of_injective_algebraMap (algebraMap ℚ_[p] K).injective, K, _, _, fg_top _ _, ⟨.id K⟩⟩
theorem isAlgClosure_of_isAlgClosed_of_isAlgebraic {k κ : Type} [Field k] [Field κ] [Algebra k κ] [IsAlgClosed κ] (h : Algebra.IsAlgebraic k κ) : IsAlgClosure k κ := ⟨‹_›, h⟩
theorem exists_conj_mulAut_hom_of_range_normal {Q E : Type} [Group Q] [Group E] {j : Q →* E} (h : Function.Injective j) [j.range.Normal] : ∃ ρ : E →* MulAut Q, ∀ e q, j (ρ e q) = e * j q * e⁻¹ :=
  ⟨(MulAut.congr (MonoidHom.ofInjective h).symm).toMonoidHom.comp MulAut.conjNormal, fun _ _ => congrArg Subtype.val ((MonoidHom.ofInjective h).apply_symm_apply _)⟩
end ProPGrothendieck.MarkedLine
