import GaussianModel.Foundations.Categories.Frames.Expressions
import GaussianModel.Foundations.Categories.Frames.DirectSums

noncomputable section
namespace GaussianFoundations.Cat.Frames
open CategoryTheory Limits MonoidalCategory Function Filter Topology MeasureTheory Statement Bridge Sorts
open scoped NNReal
variable {S D : Type} [SmallCategory D] [Abelian D] [MonoidalCategory D] [SymmetricCategory D] [Numbers D] [Statement.Rules D] [SmallCategory S]
  [MonoidalCategory S] [SymmetricCategory S] [Preadditive S] [HasFiniteBiproducts S] {ι : S ⥤ D} [ι.Braided] [ι.Additive] [Sorted ι]
  {B W : S} {L : Lin} [World L] {κ : Type} [Finite κ] {C : Constants L} {Z : Flow} {A' : Z → L.Sub Unit} {σ : Sections C A'}
  {t : Chart L (ι.obj B)} (τ : Widths σ t) {w w' : ℝ≥0} {j k : ℕ} {π : Primes Z} (K : ModelKernelFamily π σ) {ψ φ : Z → ℝ} {E F : D}

namespace Widths

def emb (k) (X : Subobject (ι.obj (τ.T.obj w))) := t (rep (fun i : Fin k => ι.map (τ.m w i)) X)

variable (l : w ≤ k) (X Y : Subobject (ι.obj (τ.T.obj w)))
include l

end Widths

structure HasKernels (t : Chart L (ι.obj B)) (A : Z → Subobject (ι.obj W)) : Prop where
  keeps : Keeps t
  near {ψ : Z → ℝ} (k : ℕ) (w : ℝ) : IsProfile ψ → K.K k ψ ⊓ σ.T k w ∈ closure (.range (t ·))
  bdl {ψ : Z → ℝ} (k : ℕ) (w : ℝ) : IsProfile ψ → Bdl (K.K k ψ ⊓ σ.T k w) → ∃ X, t X = K.K k ψ ⊓ σ.T k w
  algebraic {ψ : Z → ℝ} (k : ℕ) : IsProfile ψ → ∀ ε > 0, ∃ (V : S) (p : Pad ι B V) (d : Chart L (ι.obj V)) (X : _), p.chart d = t ∧ IsExpr A X ∧
    ∀ u, dist (d (X u)) (K.K k fun z => ψ (z * u⁻¹)) < ε

variable {K} {A : Z → Subobject (ι.obj W)} (H : HasKernels K t A)
include H

end GaussianFoundations.Cat.Frames
