module
public import AbcConjecture.NumberFields.Vojta.Effective.ProductFormula.RationalFunctions
public import AbcConjecture.NumberFields.Vojta.Cover.Statement
public import AbcConjecture.NumberFields.Vojta.PlaceClasses.Main

@[expose] public section

noncomputable section
namespace AbcNumberFields.V.EffectiveHeightInequalities.Gate
open AbcFoundations AbcFoundations.WittJets.WittPolynomials NumberField Module AbcVojtaHyperbolicity AbcNumberFields.V.Cover AbcNumberFields.V.Types AbcNumberFields.V.Taylor
open AbcNumberFields.SharpDiscriminant.Core (Model Eqn)
open AbcNumberFields.SharpDiscriminant.Rat (Jet RationalSystemLocalFacts)
open AbcNumberFields.SharpDiscriminant.Forms (FrameAlg)
open Fintype (card)
variable (G : ℕ → ℕ)

section Covers
open Polynomial

def WeightSumWith : Prop := ∀ N E : ℕ, ∃ τ : MvPolynomial (Fin N) ℤ, Bounded (G (N + E)) τ ∧ IsWeightSum E τ

def BaseExistsWith : Prop := ∀ (γ σ ν ζ φ : Type) [Fintype ζ] [Fintype φ] (𝒜 : Cover γ (σ ⊕ ν) ζ φ) (M g : ℕ)
  (τ : MvPolynomial (Fin 𝒜.W.natDegree) ℤ), M + card ζ + card φ ≤ g → CoverSize g 𝒜 → Bounded g τ →
    ∃ ℬ, CoverSize (G g) ℬ ∧ IsBase 𝒜 M τ ℬ

def ConclusionAtLifts : Prop := ∀ (γ σ ν ζ φ : Type) (𝒜 : Cover γ (σ ⊕ ν) ζ φ) (I : Ideal (MvPolynomial γ ℤ))
  (M E : ℕ) τ ℬ (d e : ℕ) (δ C r ρ : ℝ), 0 < E → 𝒜.Etale I → IsWeightSum E τ → IsBase 𝒜 M τ ℬ →
    ConclusionAt ℬ I d e δ C r ρ → ConclusionAt 𝒜 I d e δ C r ρ
end Covers

open MvPolynomial

def DeformationWith : Prop := ∀ (γ Φ B : Type) [Fintype γ] [Fintype Φ] [Fintype B] (s : ℕ) (𝓜 : Model γ s Φ B)
  (I : Ideal (MvPolynomial γ ℤ)) (g : ℕ), ModelHolds 𝓜 I → ModelComplete 𝓜 I → ModelBounded g 𝓜 → ∃ N ≤ G g,
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n t : ℕ)
    (c : γ → WittVector p K), 0 < n → Satisfies I c → ∃ ρ : Pt p Φ (O (Jet K n Φ) fun _ : Fin s => n),
      (∀ f, ∀ j < n, ((ρ f).coeff j).coeff 0 = 0 ∧ ∀ J, ((ρ f).coeff j).coeff J ∈ weightedDegreeLE p _ K 1 (N * deg p 1 J)) ∧
      ∀ (A : Type) [CommRing A] [Algebra K A] (T ε : Pt p (Fin s) A) (Θ : WittVector p A) (v : Pt p Φ A),
        IsPoint 𝓜 (fun g => WittVector.map (algebraMap K A) (c g)) T Θ v →
        (∀ J : Mon fun _ : Fin s => n, t ≤ deg p 1 J → ev K _ ε (monomial J 1) = 0) →
        ∃ (Θ' : WittVector p A) (v' : Pt p Φ A),
          IsPoint 𝓜 (fun g => WittVector.map (algebraMap K A) (c g)) (T + ε) Θ' v' ∧ ∀ f, Eqn n (v' f) (v f *
            (1 + WittVector.map (eval₂Hom (ev K _ v).toRingHom fun x => (ε x.1.1).coeff x.1.2) (ρ f)))

end AbcNumberFields.V.EffectiveHeightInequalities.Gate
