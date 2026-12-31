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

structure MatchesOutside (σ : PadicAlgCl ℓ →+* ℂ) (bad : Finset ℕ) (w : ℕ) (τ : Gal(Ω/ℚ) → PadicAlgCl ℓ) (Z : Completion.System F) : Prop where
  arithmetic : IsArithmetic bad (inclusion Ω F).range w τ
  nonempty : ∀ v : Place F, v.residueChar ∉ bad → ∃ z, z ∈ Z v
  unit : ∀ v : Place F, v.residueChar ∉ bad → ∀ z ∈ Z v, ‖z‖ = 1
  eq : ∀ v : Place F, v.residueChar ∉ bad → ∀ φ, IsFrobeniusOver v φ → ∀ i : ℕ,
    σ (τ (φ ^ i)) / (√v.residueChar : ℝ) ^ (i * w) = powerSum (residueDegree v) (Z v) i

namespace MatchesOutside

theorem mul (h : MatchesOutside σ bad w τ Z) (h' : MatchesOutside σ bad w' τ' Z') : MatchesOutside σ bad (w + w') (τ * τ') (product Z Z') where
  arithmetic := h.arithmetic.mul h'.arithmetic
  nonempty v good := by
    obtain ⟨a, ha⟩ := h.nonempty v good
    obtain ⟨b, hb⟩ := h'.nonempty v good
    exact ⟨a * b, Multiset.mem_bind.2 ⟨a, ha, Multiset.mem_map_of_mem _ hb⟩⟩
  unit v good z hz := by
    obtain ⟨a, ha, hz⟩ := Multiset.mem_bind.1 hz
    obtain ⟨b, hb, rfl⟩ := Multiset.mem_map.1 hz
    rw [norm_mul, h.unit v good a ha, h'.unit v good b hb, one_mul]
  eq v good φ hφ i := by
    rw [powerSum_product, ← h.eq v good φ hφ, ← h'.eq v good φ hφ, Pi.mul_apply, map_mul, mul_add, pow_add, div_mul_div_comm]

end MatchesOutside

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
