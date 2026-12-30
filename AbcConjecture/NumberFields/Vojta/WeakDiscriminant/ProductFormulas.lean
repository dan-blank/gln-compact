module
public import AbcConjecture.NumberFields.Vojta.WeakDiscriminant.Statement
public import AbcConjecture.NumberFields.SharpDiscriminant.Statements.ProductFormulas

@[expose] public section

noncomputable section
namespace AbcNumberFields.V
open AbcFoundations AbcFoundations.WittJets.WittPolynomials MvPolynomial NumberField Module AbcVojtaHyperbolicity
open AbcNumberFields.SharpDiscriminant.Core (Model)

def evalAt {γ ι S : Type} [CommRing S] (c : γ → S) (x : ι → S) : MvPolynomial (γ ⊕ ι) ℤ →+* S :=
  eval₂Hom (Int.castRingHom S) (Sum.elim c x)

def evalRoot {γ ι S : Type} [CommRing S] (c : γ → S) (x : ι → S) (Θ : S)
    (a : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)) : S := a.eval₂ (evalAt c x) Θ

def Satisfies {γ S : Type} [CommRing S] (I : Ideal (MvPolynomial γ ℤ)) (c : γ → S) : Prop := ∀ g ∈ I, aeval c g = 0

def HasRelation {σ F : Type} [Field F] [NumberField F] (e : ℕ) (r : ℝ) (t : σ → F) : Prop :=
  ∃ H : MvPolynomial σ F, H ≠ 0 ∧ H.totalDegree ≤ e ∧ (∀ α, ht (H.coeff α) ≤ r) ∧ eval t H = 0

def orderSum {F φ : Type} [Field F] [NumberField F] (β : φ → F) (a : InfinitePlace F → φ) (b : FinitePlace F → φ) :
    ℝ := -(∑ v : InfinitePlace F, v.mult * Real.log (v (β (a v))) + ∑ᶠ w : FinitePlace F, Real.log (w (β (b w))))

structure Cover (γ ι ζ φ : Type) where
  D : MvPolynomial (γ ⊕ ι) ℤ
  W : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)
  z : φ → ζ → Polynomial (MvPolynomial (γ ⊕ ι) ℤ)
  β : φ → Polynomial (MvPolynomial (γ ⊕ ι) ℤ)
  monic : W.Monic

namespace Cover
variable {γ σ ν ζ φ : Type} (𝒜 : Cover γ (σ ⊕ ν) ζ φ)

def Etale (I : Ideal (MvPolynomial γ ℤ)) : Prop := ∀ (S : Type) [Field S] (c : γ → S) (x : σ ⊕ ν → S) (Θ : S),
  Satisfies I c → evalAt c x 𝒜.D ≠ 0 → evalRoot c x Θ 𝒜.W = 0 → evalRoot c x Θ (Polynomial.derivative 𝒜.W) ≠ 0

def Form (p : ℕ) [Fact p.Prime] (n : ℕ) (c : γ → WittVector p (JetTheory.Kb p)) (f : φ)
    (Q₀ : O (JetTheory.Kb p) fun _ : σ => n) (R : O (JetTheory.Kb p) fun _ : ζ => n) : Prop :=
  ∀ (S : Type) [Field S] [IsAlgClosed S] [Algebra (JetTheory.Kb p) S] (x : Pt p (σ ⊕ ν) S) (Θ β : WittVector p S)
    (Z : Pt p ζ S), let c' := fun g => WittVector.map (algebraMap (JetTheory.Kb p) S) (c g)
    (evalAt c' x 𝒜.D).coeff 0 ≠ 0 → evalRoot c' x Θ 𝒜.W = 0 →
    (∀ i, evalAt c' x 𝒜.D * Z i = evalRoot c' x Θ (𝒜.z f i)) → evalAt c' x 𝒜.D * β = evalRoot c' x Θ (𝒜.β f) →
    ev (JetTheory.Kb p) _ (fun l => x (.inl l)) Q₀ = β.coeff 0 ^ p ^ (n - 1) * ev (JetTheory.Kb p) _ Z R

def HasForms (I : Ideal (MvPolynomial γ ℤ)) (n k e : ℕ) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], k < p → ∀ c : γ → WittVector p (JetTheory.Kb p), Satisfies I c →
    ∃ (m : ℕ) (Q A : Fin m → O (JetTheory.Kb p) fun _ : σ => n) (R : Fin m → φ → O (JetTheory.Kb p) fun _ : ζ => n)
      (h : MvPolynomial σ (JetTheory.Kb p)), h ≠ 0 ∧ h.totalDegree ≤ e ∧ bar p _ _ h = ∑ i, A i * Q i ∧
      ∀ i, A i ∈ weightedDegreeLE p _ _ 1 k ∧ ∀ f, R i f ∈ weightedDegreeLE p _ _ 1 k ∧ 𝒜.Form p n c f (Q i) (R i f)

def Conclusion (I : Ideal (MvPolynomial γ ℤ)) (d e : ℕ) (δ C : ℝ) : Prop := ∀ r > (0 : ℝ), ∃ ρ > (0 : ℝ),
  ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
    ∀ (J : ℝ) (c : γ → F) (t : σ ⊕ ν → F) (ϑ : F) (a : InfinitePlace F → φ) (b : FinitePlace F → φ),
      1 + Real.log |(discr F : ℝ)| ≤ ρ * J → Satisfies I c → (∀ g, ht (c g) ≤ ρ * J) → (∀ l, ht (t l) ≤ C * J) →
      ht ϑ ≤ C * J → evalAt c t 𝒜.D ≠ 0 → evalRoot c t ϑ 𝒜.W = 0 → (∀ f, evalRoot c t ϑ (𝒜.β f) ≠ 0) →
      (∀ (w : FinitePlace F) i, w (evalRoot c t ϑ (𝒜.z (b w) i) / evalAt c t 𝒜.D) ≤ 1) →
      (∀ (v : InfinitePlace F) i, v (evalRoot c t ϑ (𝒜.z (a v) i) / evalAt c t 𝒜.D) ≤ 1) →
      δ * J ≤ orderSum (fun f => evalRoot c t ϑ (𝒜.β f) / evalAt c t 𝒜.D) a b →
      HasRelation e (r * J) fun l => t (.inl l)
end Cover

def ProductFormula (q : ℕ → Prop) : Prop :=
  ∀ (γ σ ν ζ φ : Type) [Fintype γ] [Fintype σ] [Fintype ν] [Fintype ζ] [Fintype φ] (𝒜 : Cover γ (σ ⊕ ν) ζ φ)
    (I : Ideal (MvPolynomial γ ℤ)) (n k e d : ℕ), q 𝒜.W.natDegree → 0 < n → 𝒜.Etale I → 𝒜.HasForms I n k e →
    ∀ δ > (0 : ℝ), ∀ C : ℝ, 𝒜.Conclusion I d e δ C

def ModelHolds {γ Φ B : Type} {s : ℕ} (𝓜 : Model γ s Φ B) (I : Ideal (MvPolynomial γ ℤ)) : Prop :=
  ∀ (S : Type) [CommRing S] (c : γ → S) (T : Fin s → S) (Θ : S) (v : Φ → S), Satisfies I c →
    IsUnit (evalAt c T 𝓜.dl) → evalRoot c T Θ 𝓜.W = 0 → (∀ f, evalAt c T 𝓜.dl * v f = evalRoot c T Θ (𝓜.el f)) →
    IsUnit (evalRoot c T Θ (Polynomial.derivative 𝓜.W)) ∧ (∀ f, v f * v (𝓜.inv f) = 1) ∧
    (∀ i, v (𝓜.fr 𝓜.root i) = T i) ∧ v (𝓜.ph 𝓜.root) = ∏ i, T i ∧
    ∀ β ≠ 𝓜.root, evalAt c (𝓜.arg v β) (𝓜.P β) = 0 ∧
      v (𝓜.u β) * evalAt c (𝓜.arg v β) (pderiv (.inr none) (𝓜.P β)) = 1 ∧
      v (𝓜.u' β) * evalAt c (𝓜.arg v β) (pderiv (.inr (some (𝓜.pos β))) (𝓜.P β)) = 1 ∧
      v (𝓜.ph β) * v (𝓜.fr (𝓜.par β) (𝓜.pos β)) * v (𝓜.u' β) =
        -(v (𝓜.ph (𝓜.par β)) * v (𝓜.fr β (𝓜.pos β)) * v (𝓜.u β))

def ModelComplete {γ Φ B : Type} {s : ℕ} (𝓜 : Model γ s Φ B) (I : Ideal (MvPolynomial γ ℤ)) : Prop :=
  ∃ a a' b e : Φ, ∀ (S : Type) [CommRing S] (c : γ → S) (T : Fin s → S) (Θ : S) (v : Φ → S), Satisfies I c →
    IsUnit (evalAt c T 𝓜.dl) → evalRoot c T Θ 𝓜.W = 0 → (∀ f, evalAt c T 𝓜.dl * v f = evalRoot c T Θ (𝓜.el f)) →
    v a - v a' = Θ ∧ v b * evalAt c T 𝓜.dl = 1 ∧ v e * evalRoot c T Θ (Polynomial.derivative 𝓜.W) = 1

end AbcNumberFields.V
