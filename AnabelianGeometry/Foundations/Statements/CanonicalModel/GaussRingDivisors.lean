import Mathlib
import AnabelianGeometry.Foundations.Statements.CurveModels.Constants
import AnabelianGeometry.Foundations.CurvesGoodReduction.GoodReduction.RankOneStatements
import AnabelianGeometry.Foundations.Statements.CanonicalModel.Basic
noncomputable section
open Classical IntermediateField IsLocalRing
namespace PadicSections.G.ShimuraCanonicalModel
open PadicSections.B PadicSections.V
open ArtinSchreierPicard (Val)
structure Gd (p : ℕ) (O : ValuationSubring ℂ) (F : Type) [Field F] [Algebra ℂ F] where
  Fb : Type
  fi : Field Fb
  ag : Algebra (ResidueField O) Fb
  G : GoodRed ℂ O F Fb
  rd : HPlace ℂ F → HPlace (ResidueField O) Fb
  x : F
  ok : IsPadicPlaceOfComplex p O ∧ (∀ V W, G.RedAt V W ↔ rd V = W) ∧ x ∈ G.A ∧ Transcendental (ResidueField O) (G.red x) ∧
    0 < Module.finrank ℂ⟮x⟯ F ∧ Module.finrank ℂ⟮x⟯ F = Module.finrank (ResidueField O)⟮G.red x⟯ Fb
attribute [instance] Gd.fi Gd.ag
section D
variable {p : ℕ} {O : ValuationSubring ℂ} {F F₁ F' : Type} [Field F] [Algebra ℂ F] [Field F₁] [Algebra ℂ F₁] [Field F'] [Algebra ℂ F']
def dg (i : F →ₐ[ℂ] F') : ℕ := Module.finrank i.fieldRange F'
def ValuationSubringLiesOverAlong (i : F →ₐ[ℂ] F') (A : ValuationSubring F) (w : ValuationSubring F') : Prop := ∀ a, i a ∈ w ↔ a ∈ A
def IsUnramifiedEmbedding (i : F →ₐ[ℂ] F') : Prop := ∀ (V : HPlace ℂ F) (V' : HPlace ℂ F') t, ValuationSubringLiesOverAlong i V.1 V'.1 → IsUnif V t → IsUnif V' (i t)
def fw (i : F →ₐ[ℂ] F') (w : ValuationSubring F') : ℕ := Module.finrank (Subfield.closure {r | ∃ a h, r = residue w ⟨i a, h⟩}) (ResidueField w)
def HasConstantValueGroup (w : ValuationSubring F') : Prop := ∀ a ≠ (0 : F'), ∃ c : ℂ, w.valuation (c • a) = 1
variable (M : Gd p O F) (M₁ : Gd p O F₁) (i : F →ₐ[ℂ] F') (i₁ : F₁ →ₐ[ℂ] F')
def DegreeLtPrime : Prop := Module.finrank ℂ⟮M.x⟯ F < p
def IsDiscParameter₃ (V : HPlace ℂ F) (u : F) : Prop := u ∈ M.G.A ∧ (∀ P, M.rd P = M.rd V → u ∈ P.1) ∧ IsUnif (M.rd V) (M.G.red u) ∧ Val V u 0
def IsSmallDegreeUnramifiedCover : Prop := DegreeLtPrime M ∧ IsUnramifiedEmbedding i ∧ 0 < dg i ∧ dg i ≤ p + 1 ∧ dg i ≠ p
def IsCompatibleUnramifiedCoverPair : Prop := IsSmallDegreeUnramifiedCover M i ∧ IsSmallDegreeUnramifiedCover M₁ i₁ ∧ ∀ w, ValuationSubringLiesOverAlong i M.G.A w ↔ ValuationSubringLiesOverAlong i₁ M₁.G.A w
def IsDiscParameterRatio (V' : HPlace ℂ F') (c : ℂ) : Prop := ∃ V V₁ u u₁, ValuationSubringLiesOverAlong i V.1 V'.1 ∧ ValuationSubringLiesOverAlong i₁ V₁.1 V'.1 ∧ IsDiscParameter₃ M V u ∧ IsDiscParameter₃ M₁ V₁ u₁ ∧ Val V' (i₁ u₁ / i u) c
def IsUnramifiedGaloisLExtension₃ (l : ℕ) : Prop := 0 < dg i ∧ IsUnramifiedEmbedding i ∧ IsGalois i.fieldRange F' ∧ IsPGroup l (F' ≃ₐ[i.fieldRange] F')
end D
def P0 : Prop := ∀ p O, IsPadicPlaceOfComplex p O → ClosedRk1 ℂ O ∧ CharP (ResidueField O) p
def A1 : Prop := ∀ (F : Type) [Field F] [Algebra ℂ F], IsFunField ℂ F → ∃ x : F, ∀ Φ : Finset F, 0 ∉ Φ → ∃ T : Finset ℂ, ∀ p O, IsPadicPlaceOfComplex p O → (∀ a ∈ T, a ∈ O) →
  ∃ M : Gd p O F, M.x = x ∧ DegreeLtPrime M ∧ ∀ f ∈ Φ, M.G.A.valuation f = 1
def AA : Prop := ∀ (F : Type) [Field F] [Algebra ℂ F] (Φ : Finset F) (Y : Finset (HPlace ℂ F)), IsFunField ℂ F → ∃ T : Finset ℂ, ∀ p O, IsPadicPlaceOfComplex p O → (∀ a ∈ T, a ∈ O) →
  ∃ M : Gd p O F, DegreeLtPrime M ∧ (∀ f ∈ Φ, f ∈ M.G.A) ∧ Set.InjOn M.rd Y
def R1 : Prop := ∀ (p : ℕ) (O : ValuationSubring ℂ) (F : Type) [Field F] [Algebra ℂ F] (M : Gd p O F), Function.Surjective M.rd ∧ Infinite (HPlace (ResidueField O) M.Fb) ∧
  (∀ V, ∀ a ∈ M.G.A, (∀ P, M.rd P = M.rd V → a ∈ P.1) → ∃ c : O, Val V a c.1 ∧ Val (M.rd V) (M.G.red a) (residue O c)) ∧
  ∀ V (n : ℕ), (∀ a ∈ M.G.A, a ∈ LSp (Finsupp.single V (n : ℤ)) → M.G.red a ∈ LSp (Finsupp.single (M.rd V) (n : ℤ))) ∧
    (2 * M.G.genus ≤ n → ∀ b ∈ LSp (Finsupp.single (M.rd V) (n : ℤ)), ∃ a ∈ M.G.A, a ∈ LSp (Finsupp.single V (n : ℤ)) ∧ M.G.red a = b)
def R2 : Prop := ∀ (p : ℕ) (O : ValuationSubring ℂ) (F : Type) [Field F] [Algebra ℂ F] (M : Gd p O F), ∀ V, (∀ Q, M.rd Q ≠ M.rd V → ∃ u, IsDiscParameter₃ M V u ∧ ∀ P : HPlace ℂ F, P ≠ Q → u ∈ P.1) ∧ ∀ u, IsDiscParameter₃ M V u →
  (∀ P, M.rd P = M.rd V → ∃ c, O.valuation c < 1 ∧ IsUnif P (u - algebraMap ℂ F c)) ∧ IsUnif V u ∧ ∀ u', IsDiscParameter₃ M V u' → ∃ c, O.valuation c = 1 ∧ Val V (u' / u) c
def N1 : Prop := ∀ (p : ℕ) (O : ValuationSubring ℂ) (F F' : Type) [Field F] [Algebra ℂ F] [Field F'] [Algebra ℂ F'] (M : Gd p O F) (i : F →ₐ[ℂ] F'), 0 < dg i → IsFunField ℂ F' ∧
  ∃ s : Finset (ValuationSubring F'), (∀ w, w ∈ s ↔ ValuationSubringLiesOverAlong i M.G.A w) ∧ ∑ w ∈ s, fw i w = dg i ∧ ∀ w ∈ s, 0 < fw i w ∧ HasConstantValueGroup w
def K1 : Prop := ∀ (p : ℕ) (O : ValuationSubring ℂ) (F : Type) [Field F] [Algebra ℂ F] (M : Gd p O F) (B : ValuationSubring F) (l : ℕ) (f : F) (D : HDiv ℂ F), (∀ c, algebraMap ℂ F c ∈ B ↔ c ∈ O) → B ≠ M.G.A →
  l ≠ 0 → f ≠ 0 → IsDivOf ℂ F f (l • D) → ∃ g, B.valuation (f / g ^ l - 1) < 1
def L7 : Prop := ∀ (p l : ℕ) (O : ValuationSubring ℂ) (F F₁ K K₁ E : Type) [Field F] [Algebra ℂ F] [Field F₁] [Algebra ℂ F₁] [Field K] [Algebra ℂ K] [Field K₁] [Algebra ℂ K₁]
  [Field E] [Algebra ℂ E] (M : Gd p O F) (M₁ : Gd p O F₁) (i : F →ₐ[ℂ] K) (i₁ : F₁ →ₐ[ℂ] K₁) (j : K →ₐ[ℂ] E) (j₁ : K₁ →ₐ[ℂ] E) (P : Subgroup (E ≃ₐ[ℂ] E)),
  l.Prime → l ≠ p → IsUnramifiedGaloisLExtension₃ i l → IsUnramifiedGaloisLExtension₃ i₁ l → 0 < dg j → dg j < Nat.card P → (∀ s ∈ P, (∀ a, s (j (i a)) = j (i a)) ∧ (∀ a, s (j₁ (i₁ a)) = j₁ (i₁ a)) ∧ ((∀ a, s (j₁ a) = j₁ a) → s = 1)) →
  ∀ w, ValuationSubringLiesOverAlong (j.comp i) M.G.A w → ValuationSubringLiesOverAlong (j₁.comp i₁) M₁.G.A w
def E1 : Prop := ∀ (p : ℕ) (O : ValuationSubring ℂ) (F F₁ F' : Type) [Field F] [Algebra ℂ F] [Field F₁] [Algebra ℂ F₁] [Field F'] [Algebra ℂ F'] (M : Gd p O F) (M₁ : Gd p O F₁) (i : F →ₐ[ℂ] F') (i₁ : F₁ →ₐ[ℂ] F'), IsCompatibleUnramifiedCoverPair M M₁ i i₁ → ∀ V' c, IsDiscParameterRatio M M₁ i i₁ V' c → O.valuation (p : ℂ) ≤ O.valuation c ∧
  (O.valuation c < 1 → dg i₁ = p + 1 ∧ ∃ w, ValuationSubringLiesOverAlong i₁ M₁.G.A w ∧ ∀ D : Derivation ℂ F' F', D (i₁ M₁.x) = 1 → D (i M.x) ∉ w)
end PadicSections.G.ShimuraCanonicalModel
