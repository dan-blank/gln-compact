import ArtinConjecture.GaloisFields.Statements.Triangulation.TruncationTriangulation
import ArtinConjecture.GaloisFields.Topology.InvariantFans.PolyhedralFanStatements
import ArtinConjecture.GaloisFields.Statements.RelativeHomology.TopDegree
set_option autoImplicit false
open NumberField Matrix MeasureTheory
open scoped Classical
noncomputable section
namespace ArtinGalois.RelativeCycleDegree
open ArtinGalois.Z ArtinGalois.FundamentalChainEigenclass ArtinSoluble

variable {K : Type} [Field K] [NumberField K] {N : ℕ}

def RelCyc (X : Setup K N) (c : ℝ) (ch : (Fin (Fintype.card X.ι) → X.Z) →₀ ℤ) : Prop :=
  ∀ (e : Fintype.card X.ι = Fintype.card X.ι - 1 + 1) (f : (Fin (Fintype.card X.ι - 1) → X.Z) → ℤ),
    (∀ g t, f (fun a => X.vertexAction₂ g (t a)) = f t) → (∀ t, X.Bdc c (Finset.univ.image t) → f t = 0) →
    ∑ σ ∈ ch.support, ch σ * ∑ k : Fin (Fintype.card X.ι - 1 + 1), (-1) ^ k.val * f (fun a => σ (e ▸ k.succAbove a)) = 0

def IsChainInConeComponent (X : Setup K N) (P : (Fin (Fintype.card X.ι + 1) → X.Z) →₀ ℤ) : Prop :=
  ∀ τ ∈ P.support, (∀ i, (τ i).1 ∈ X.cone) ∧ ∀ i j, (τ i).2 = (τ j).2

def IsBoundarySimplexChain (X : Setup K N) (c : ℝ) (R : (Fin (Fintype.card X.ι) → X.Z) →₀ ℤ) : Prop :=
  ∀ σ ∈ R.support, (∀ i, (σ i).1 ∈ X.cone) ∧ (∀ i j, (σ i).2 = (σ j).2) ∧ X.Bdc c (Finset.univ.image σ)

def IsSmallChain (X : Setup K N) (D : (Fin (Fintype.card X.ι) → X.Z) →₀ ℤ) : Prop :=
  ∀ σ ∈ D.support, (∀ i, (σ i).1 ∈ X.cone) ∧ (∀ i j, (σ i).2 = (σ j).2) ∧ ArtinGalois.SmallTriangulationOrientation.Small X σ

def chainPairing (X : Setup K N) (D : (Fin (Fintype.card X.ι) → X.Z) →₀ ℤ) (f : (Fin (Fintype.card X.ι) → X.Z) → ℂ) : ℂ :=
  ∑ σ ∈ D.support, (D σ : ℂ) * f σ

def boundaryPairing (X : Setup K N) (P : (Fin (Fintype.card X.ι + 1) → X.Z) →₀ ℤ) (f : (Fin (Fintype.card X.ι) → X.Z) → ℂ) : ℂ :=
  ∑ τ ∈ P.support, (P τ : ℂ) * ∑ k : Fin (Fintype.card X.ι + 1), (-1 : ℂ) ^ k.val * f (fun i => τ (k.succAbove i))

end ArtinGalois.RelativeCycleDegree
