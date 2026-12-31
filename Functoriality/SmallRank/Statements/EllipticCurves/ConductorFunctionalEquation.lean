import Mathlib
import Functoriality.SmallRank.Statements.SerreFontaineMazur.OrdinaryWeightTwo
open NumberField IsDedekindDomain Complex
open scoped Classical
noncomputable section
namespace TotallyRealModularity
variable {F : Type} [Field F] [NumberField F] (W : WeierstrassCurve F)
section swan
variable (L : Type) [Field L] [NumberField L] [Algebra F L] (P : Ideal (𝓞 L))
variable (F) in
def ramGrp (i : ℕ) : Set Gal(L/F) := {σ | ∀ x : 𝓞 L, σ • x - x ∈ P ^ (i + 1)}
def torFix (l : ℕ) (S : Set Gal(L/F)) : Set (W.baseChange L).toAffine.Point :=
  {Q | l • Q = 0 ∧ ∀ σ ∈ S, WeierstrassCurve.Affine.Point.map (W' := W.toAffine) (σ : L →ₐ[F] L) Q = Q}
def swanConductorOfTorsionPoints (l : ℕ) : ℚ := ∑ᶠ i : ℕ, (Nat.card (ramGrp F L P (i + 1)) : ℚ) / Nat.card (ramGrp F L P 0) *
  (2 - Nat.log l (Nat.card (torFix W L l (ramGrp F L P (i + 1)))))
end swan
def IsCond (f : HeightOneSpectrum (𝓞 F) → ℕ) : Prop := ∀ v, (Good W v → f v = 0) ∧
  ((minEq W v).HasMultiplicativeReduction (v.adicCompletionIntegers F) → f v = 1) ∧
  ((minEq W v).HasAdditiveReduction (v.adicCompletionIntegers F) → ∀ l : ℕ, l.Prime → l ≠ 2 → (l : 𝓞 F) ∉ v.asIdeal →
    ∀ (L : Type) [Field L] [NumberField L] [Algebra F L] [IsGalois F L] (P : Ideal (𝓞 L)), P.IsPrime →
      P.LiesOver v.asIdeal → Nat.card (torFix W L l ∅) = l ^ 2 → (f v : ℚ) = 2 + swanConductorOfTorsionPoints W L P l)
def badReductionCoefficient (v : HeightOneSpectrum (𝓞 F)) : ℤ :=
  if (minEq W v).HasSplitMultiplicativeReduction (v.adicCompletionIntegers F) then 1
  else if (minEq W v).HasMultiplicativeReduction (v.adicCompletionIntegers F) then -1 else 0
end TotallyRealModularity
