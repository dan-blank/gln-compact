import Reciprocity.FontaineMazur.Automorphy.EllipticTwists.Forms
import Reciprocity.FontaineMazur.EllipticCurves.Purity

noncomputable section

open NumberField Filter
open scoped ComplexConjugate

namespace FontaineMazurTheory.Automorphy.EllipticTwists

open Completion Completion.Descent Character Character.Euler

open Traces.Galois

variable {F Ω : Type} [Field F] [NumberField F] [Field Ω] [Algebra F Ω] [CharZero Ω] {ℓ w w' : ℕ} [Fact ℓ.Prime]
  {bad bad' : Finset ℕ} {τ τ' : Gal(Ω/ℚ) → PadicAlgCl ℓ} {Z Z' : Completion.System F} {σ : PadicAlgCl ℓ →+* ℂ}

variable [IsGalois ℚ Ω] [IsAlgClosed Ω]

theorem hasInner_of_irreducible (h : Matches σ w τ Z) (irr : IsIrreducibleTrace (inclusion Ω F).range τ) : HasInner (traces Z) (traces Z) 1 := by
  obtain ⟨K, _, _, law, χ, curve, -, models⟩ := exists_models (J := Unit) (ι := Unit) (F := fun _ => F) (isRational_one Ω σ) fun _ _ => h
  obtain ⟨M, has⟩ := models ()
  obtain ⟨g, hg, norm⟩ := has ()
  have cont := M.continuous hg
  obtain ⟨m, hm, mean⟩ := (M.shows (M.mul hg (M.conjugate hg))).exists_mean curve
  simp only [fieldSums_one, sum_product_conjugate, Complex.ofReal_pow, ← Complex.mul_conj'] at mean
  refine Eq.subst (motive := PrimeMean _) ((Complex.ofReal_injective (hm.trans ?_)).trans (norm irr)) mean
  rw [← MeasureTheory.integral_finsetSum _ fun r _ => integrable_of_sheet (f := fun x => ‖g r x‖ ^ 2) (by fun_prop) _, ← integral_complex_ofReal]
  simp [Complex.mul_conj']

end FontaineMazurTheory.Automorphy.EllipticTwists
