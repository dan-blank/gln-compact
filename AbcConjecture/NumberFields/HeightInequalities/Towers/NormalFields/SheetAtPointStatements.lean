module
public import AbcConjecture.NumberFields.Vojta.TripleExponential.NormalFields
public import AbcConjecture.NumberFields.HeightInequalities.Effective.GenericPoint.EtaleRelations

@[expose] public section

noncomputable section
namespace AbcNumberFields.V.Four
open MvPolynomial NumberField AbcVojtaHyperbolicity AbcNumberFields.V.EffectiveHeightInequalities
open AbcNumberFields.V.EffSharp.Adjunction (subst RelativeLift)
open Fintype (card)

namespace SheetAtPointParts

def system {σ : Type} {r : ℕ} (𝓛 : Locus σ r) : σ ⊕ Fin r → MvPolynomial (𝓛.γ ⊕ σ ⊕ Fin r) ℤ :=
  Sum.elim (fun i => rename (Sum.map id Sum.inl) (𝓛.R i)) 𝓛.ρ

def free {σ : Type} {r : ℕ} (𝓛 : Locus σ r) : Fin 𝓛.s ↪ σ ⊕ Fin r :=
  𝓛.e.trans ⟨Sum.inl, Sum.inl_injective⟩

def JointEtale : Prop := ∀ (σ : Type) [Fintype σ] [DecidableEq σ] (r : ℕ) (𝓛 : Locus σ r) (x : σ ⊕ Fin r → ℚ) V A,
  𝓛.At x V A → EtaleAt (Finset.univ.map (free 𝓛)) (fun i => subst 𝓛.c (system 𝓛 i)) x

def SlopesAtPoint : Prop := ∀ (σ : Type) [Fintype σ] [DecidableEq σ] (r : ℕ) (𝓛 : Locus σ r) (x : σ ⊕ Fin r → ℚ) V A
  (γ : Type) [Fintype γ] (𝒮 : Sheet γ 𝓛.s (σ ⊕ Fin r)) (c : γ → ℚ) (j : 𝓛.γ → γ) (ϑ : ℚ), c ∘ j = 𝓛.c →
  𝓛.At x V A → 𝒮.Regular c (fun i => x (.inl (𝓛.e i))) ϑ → 𝒮.coord c (fun i => x (.inl (𝓛.e i))) ϑ = x →
  (∀ (S : Type) [CommRing S] [Algebra ℚ S] (t : Fin 𝓛.s → S) (θ : S), evalRoot (algebraMap ℚ S ∘ c) t θ 𝒮.W = 0 →
    IsUnit (evalRoot (algebraMap ℚ S ∘ c) t θ 𝒮.B) →
    let y := fun l => evalRoot (algebraMap ℚ S ∘ c) t θ (𝒮.A l) * Ring.inverse (evalRoot (algebraMap ℚ S ∘ c) t θ 𝒮.B)
    (∀ i, evalAt (algebraMap ℚ S ∘ c) y (rename (Sum.map j id) (system 𝓛 i)) = 0 ∨ i ∈ Set.range (free 𝓛)) ∧
      ∀ i, y (free 𝓛 i) = t i) →
  ∀ i l, 𝒮.logSlope c (fun i => x (.inl (𝓛.e i))) ϑ (Sum.elim 0 (Pi.single i 1)) l = A i l / x l

end SheetAtPointParts
end AbcNumberFields.V.Four
