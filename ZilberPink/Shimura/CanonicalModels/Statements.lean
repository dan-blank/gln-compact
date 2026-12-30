import ZilberPink.Shimura.Analysis.Statements
set_option autoImplicit false
noncomputable section
namespace ShimuraZilberPink.CanonicalModels
open Matrix Complex Filter Topology
open SiegelZilberPink (Par)

section
variable (D : LieLatticeDatum)
abbrev DomainFunction := CoordVector D.n ℝ → ℂ
def sl (g : SquareMatrix₁₁ D.n ℝ) (k : ℕ) (f : DomainFunction D) : DomainFunction D := fun y => f (g *ᵥ y) / D.canonicalAutomorphyFactor (g.map ofReal) y ^ k
def lieDerivSlash (k : ℕ) (x : CoordVector D.n ℝ) (f : DomainFunction D) : DomainFunction D := fun y =>
  deriv (fun t : ℝ => sl D (NormedSpace.exp (ad D.L ℝ (t • x))) k f y) 0
def jet (k : ℕ) (w : List (CoordVector D.n ℂ)) (f : DomainFunction D) : DomainFunction D :=
  w.foldr (fun x f y => lieDerivSlash D k (re ∘ x) f y + I * lieDerivSlash D k (im ∘ x) f y) f
def HolAt (f : DomainFunction D) (y : CoordVector D.n ℝ) : Prop := ∃ φ, AnalyticAt ℂ φ (D.co D.y₀ y) ∧ ∀ᶠ x in 𝓝[D.X] y, f x = φ (D.co D.y₀ x)
structure GermConjugation where
  σ : ℂ ≃+* ℂ
  y : CoordVector D.n ℝ
  y' : CoordVector D.n ℝ
  h : SquareMatrix₁₁ D.n ℂ
  s : ℂ
  ok : y ∈ D.X ∧ y' ∈ D.X ∧ N.Aut D h ∧ s ≠ 0 ∧ D.pl y' * h * (D.pl y).map σ = h * (D.pl y).map σ
def IsSpanProjector (e : SquareMatrix₁₁ D.n ℝ) : Prop := (∀ y ∈ D.X, e *ᵥ y = y) ∧ ∀ v, e *ᵥ v ∈ Submodule.span ℝ D.X ∧
  ∀ y ∈ D.X, ad D.L ℝ y *ᵥ (v - e *ᵥ v) = 0
variable {D}
def GermConjugation.J (c : GermConjugation D) (k : ℕ) (f f' : DomainFunction D) : Prop := HolAt D f c.y ∧ HolAt D f' c.y' ∧ ∀ w : List (CoordVector D.n ℚ),
  c.σ (jet D k (w.map fun x => cc (cq x)) f c.y) = c.s ^ k * jet D k (w.map fun x => c.h *ᵥ cc (cq x)) f' c.y'
end
end ShimuraZilberPink.CanonicalModels
