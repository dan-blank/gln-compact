import Mathlib
import ForMathlib.Compatibility.ShortNames
import Functoriality.SmallRank.TraceFormula.UnitaryComparison.Defs
import Functoriality.SmallRank.TraceFormula.UnitaryComparison.EquivariantChoice
section

open scoped NumberField TensorProduct Matrix Topology Classical ComplexConjugate ComplexOrder
open IsDedekindDomain NumberField AutomorphyLiftingStatement MeasureTheory DefiniteUnitaryGroup Polynomial
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
noncomputable section
namespace UnitaryTraceComparison.G1
variable {n : ℕ} {E : Type} [Field E] [NumberField E] [IsCMField E]
  {B : Type} [DivisionRing B] [Algebra E B] [StarRing B] [StarModule E B] [FiniteDimensional E B]
  {C : AdConj E} {S : Finset (Pl E)}
  {K : Type} [Field K] [Algebra E K] [StarRing K] [StarModule E K] [FiniteDimensional E K] (ι : K →ₐ[E] B) {g : K}

theorem finiteAdelicAdjoint_mul (x y : FiniteAdelicUnits E B) : dgF C (x * y) = dgF C y * dgF C x := Units.ext (adjointInvolution_mul _ _ _ _)
theorem finiteAdelicAdjoint_inv (x : FiniteAdelicUnits E B) : dgF C x⁻¹ = (dgF C x)⁻¹ := rfl
theorem rationalToFiniteAdelicUnits_val (b : Bˣ) : (rationalToFiniteAdelicUnits b : FiniteAdelicUnits E B).val = 1 ⊗ₜ b.val := rfl
theorem finiteAdelicAdjoint_rational (b : Bˣ) : dgF C (rationalToFiniteAdelicUnits b : FiniteAdelicUnits E B) = rationalToFiniteAdelicUnits (star b) := Units.ext (by
  show dag B (adc C) (1 ⊗ₜ b.val) = 1 ⊗ₜ star b.val
  rw [dagger_tmul₂, map_one])
variable (A : Arch n (E := E) B)
def ψu (i : A.I) : Bˣ →* G n := Units.map (A.ψ i).toMonoidHom
theorem ψu_val (i : A.I) (b : Bˣ) : (ψu A i b).val = A.ψ i b := rfl
theorem emb_star (φ : E →+* ℂ) (x : E) : φ (star x) = conj (φ x) := IsCMField.complexEmbedding_complexConj E φ x
theorem emb_cases (φ : E →+* ℂ) : ∃ i, φ = A.φ i ∨ ComplexEmbedding.conjugate φ = A.φ i := by
  obtain ⟨i, hi⟩ := A.bij.2 (InfinitePlace.mk φ)
  exact ⟨i, InfinitePlace.mk_eq_iff.1 hi.symm⟩
end UnitaryTraceComparison.G1
end
end
section

open scoped NumberField TensorProduct Matrix Topology Classical ComplexConjugate ComplexOrder
open IsDedekindDomain NumberField AutomorphyLiftingStatement MeasureTheory DefiniteUnitaryGroup Polynomial
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
noncomputable section
namespace UnitaryTraceComparison.G1
variable {n : ℕ} {E : Type} [Field E] [NumberField E] [IsCMField E]
  {B : Type} [DivisionRing B] [Algebra E B] [StarRing B] [StarModule E B] [FiniteDimensional E B]
  {C : AdConj E} {S : Finset (Pl E)}
  (Z : Setup n B C S) (A : Arch n (E := E) B) (b : Bump n) (N : ℕ) (i₀ : A.I) (L : Lev E) (hf : Half E)
  (f : FiniteAdelicUnitaryGroup₄ B C → ℂ)

def fl (y : A.I → G n) (i : A.I) : G n := if i = i₀ then -y i else y i
include Z in
theorem reducedNorm_eq_det_archimedean (i : A.I) (h : B) : A.φ i (reducedNorm₂ n E h) = (A.ψ i h).det := by
  obtain ⟨Ψ, hΨ⟩ := Z.N.cx (A.φ i) (A.ψ i) (A.scal i)
  letI := (A.φ i).toAlgebra
  have := (Z.N.cp ℂ Ψ (1 ⊗ₜ h)).2
  rwa [Z.N.rat, hΨ, one_smul] at this

theorem van (hn : Odd n) (lh : HermitianCongruenceUnitsAreNorms Z) (rc : Rec C) {h : Bˣ} (h1 : star h = h) (x : FiniteAdelicUnits E B)
    (hJ : dgF C x * rationalToFiniteAdelicUnits h * x ∈ FiniteAdelicCongruenceUnits Z L) (hp : ∀ i, (fl A i₀ (fun i => ψu A i h) i).val.PosDef) : False := by
  have dd : dgF C (dgF C x) = x := Units.ext (by
    show dag B (adc C) (dag B (adc C) x.val) = x.val
    induction x.val with
    | zero => simp
    | add x y a b => simp only [map_add, a, b]
    | tmul a y => simp [dagger_tmul₂, (adc C).invol])
  obtain ⟨j, -, hj⟩ := lh L _ hJ (by simp only [finiteAdelicAdjoint_mul, dd, finiteAdelicAdjoint_rational, h1, mul_assoc])
  have e : (rationalToFiniteAdelicUnits h : FiniteAdelicUnits E B) = dgF C (j * x⁻¹) * (j * x⁻¹) := by
    rw [finiteAdelicAdjoint_mul, finiteAdelicAdjoint_inv, mul_assoc, ← mul_assoc _ j, ← hj]; group
  generalize j * x⁻¹ = y at e
  have sg : ∀ i, 0 < A.φ i (reducedNorm₂ n E h.val) * if i = i₀ then -1 else 1 := fun i => by
    have := (hp i).det_pos
    rw [reducedNorm_eq_det_archimedean Z]
    by_cases hi : i = i₀
    · simpa [fl, hi, ψu_val, Matrix.det_neg, hn.neg_one_pow] using this
    · simpa [fl, hi, ψu_val] using this
  refine rc (reducedNorm₂ n E h.val) ((A.φ i₀).injective ?_) ⟨⟨reducedNorm₂ n _ y.val, reducedNorm₂ n _ (y⁻¹).val, ?_, ?_⟩, ?_⟩
    (InfinitePlace.mk (A.φ i₀)) fun φ => ?_
  · rw [emb_star, reducedNorm_eq_det_archimedean Z, ← RCLike.star_def, ← Matrix.det_conjTranspose, ← A.adj,
      show star h.val = h.val from congrArg Units.val h1]
  · rw [← Z.N.mul, Units.mul_inv, Z.N.one]
  · rw [← Z.N.mul, Units.inv_mul, Z.N.one]
  · rw [← Z.N.rat, ← rationalToFiniteAdelicUnits_val, e, Units.val_mul, Z.N.mul]
    exact congrArg (· * _) (Z.N.dag _ (adc C) _)
  · obtain ⟨i, e⟩ := emb_cases A φ
    have a : InfinitePlace.mk φ = InfinitePlace.mk (A.φ i) := InfinitePlace.mk_eq_iff.2 e
    have c : (φ (reducedNorm₂ n E h.val)).re = (A.φ i (reducedNorm₂ n E h.val)).re := by
      rcases e with e | e <;> simp [← e]
    have := (Complex.pos_iff.1 (sg i)).1
    rw [a, c, A.bij.1.eq_iff]
    by_cases hi : i = i₀ <;> simpa [hi] using this

variable {A b N i₀} {γ h d : Bˣ}
end UnitaryTraceComparison.G1
end
end
section

open scoped NumberField TensorProduct Matrix Topology Classical ComplexConjugate ComplexOrder
open IsDedekindDomain NumberField AutomorphyLiftingStatement MeasureTheory DefiniteUnitaryGroup Polynomial
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
noncomputable section
namespace UnitaryTraceComparison.G1
variable {n : ℕ} {E : Type} [Field E] [NumberField E] [IsCMField E]
  {B : Type} [DivisionRing B] [Algebra E B] [StarRing B] [StarModule E B] [FiniteDimensional E B]
  {C : AdConj E} {S : Finset (Pl E)}
  (Z : Setup n B C S) (A : Arch n (E := E) B) (b : Bump n) (N : ℕ) (i₀ : A.I) (L : Lev E) (hf : Half E)
  (f : FiniteAdelicUnitaryGroup₄ B C → ℂ)

theorem rat_inj : Function.Injective (rationalToFiniteAdelicUnits : Bˣ →* FiniteAdelicUnits E B) := fun _ _ h =>
  Units.ext (incl_inj (congrArg Units.val h))
end G1
open G1

end UnitaryTraceComparison
end
end
