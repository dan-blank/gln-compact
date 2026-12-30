module
public import AbcConjecture.NumberFields.Vojta.Effective.Statement
public import AbcConjecture.NumberFields.Vojta.Effective.Size.Statement
public import AbcConjecture.NumberFields.Vojta.WeakDiscriminant.ProductFormulas
public import AbcConjecture.NumberFields.UniformInequality.ExplicitBounds

@[expose] public section

noncomputable section
namespace AbcNumberFields.V.EffectiveHeightInequalities
open AbcVojtaHyperbolicity NumberField Height MvPolynomial Module
open AbcNumberFields.SharpDiscriminant.Core (Model)

def CalcOWith (G : ℕ → ℕ) : Prop := ∀ (d : ℕ) (ι κ : Type) [Fintype ι] [Fintype κ] (n s k : ℕ), Fintype.card ι ≤ k →
  Fintype.card κ ≤ k → d ≤ k → 0 < n → n ≤ k → s ≤ k → NumberFieldCalculus d ι κ n s k (G k) (G k)

def ModelBounded (g : ℕ) {γ Φ B : Type} [Fintype γ] [Fintype Φ] [Fintype B] {s : ℕ} (𝓜 : Model γ s Φ B) : Prop :=
  s + Fintype.card γ + Fintype.card Φ + Fintype.card B ≤ g ∧ Bounded g 𝓜.dl ∧ BoundedPoly g 𝓜.W ∧
    (∀ f, BoundedPoly g (𝓜.el f)) ∧ ∀ β, Bounded g (𝓜.P β)

structure State (σ : Type) : Type 1 where
  γ : Type
  [fintype : Fintype γ]
  U : Finset γ
  H : γ → MvPolynomial γ ℤ
  T : Finset σ
  R : σ → MvPolynomial (γ ⊕ σ) ℤ

attribute [instance] State.fintype

def State.Size {σ : Type} (S : State σ) (g : ℕ) : Prop :=
  Fintype.card S.γ ≤ g ∧ (∀ j, Bounded g (S.H j)) ∧ ∀ i, Bounded g (S.R i)

def State.IsEtaleAtPoint {σ F : Type} [Fintype σ] [Field F] (S : State σ) (c : S.γ → F) (t : σ → F) : Prop :=
  EtaleAt S.U S.H c ∧ EtaleAt S.T (fun i => (aeval (Sum.elim (fun j => C (c j)) X) (S.R i) : MvPolynomial σ F)) t

def State.free {σ F : Type} (S : State σ) (c : S.γ → F) (t : σ → F) : S.U ⊕ S.T → F :=
  Sum.elim (fun j => c j) fun i => t i

def NextState (G : ℕ → ℕ) : Prop := ∀ (g : ℕ) (σ F : Type) [Fintype σ] [Field F] [NumberField F] (S : State σ)
  (c : S.γ → F) (t : σ → F), Fintype.card σ ≤ g → S.Size g → S.IsEtaleAtPoint c t →
  (Exceptional g (S.free c t) → ∃ (S' : State σ) (c' : S'.γ → F), S'.Size (G g) ∧ S'.IsEtaleAtPoint c' t ∧ (∀ j', ∃ j, c' j' = c j) ∧
    (S'.T.card < S.T.card ∨ S'.T = S.T ∧ S'.U.card < S.U.card)) ∧
  ∀ r : ℝ, (HasRelation g r fun i : S.T => t i) → ∃ (S' : State σ) (c' : S'.γ → F), S'.Size (G g) ∧ S'.IsEtaleAtPoint c' t ∧
    (∀ j', (∃ j, c' j' = c j) ∨ ht (c' j') ≤ r) ∧ S'.T.card < S.T.card

def QuotHeight (G : ℕ → ℕ) : Prop := ∀ (g : ℕ) (F ι : Type) [Field F] [NumberField F] [Fintype ι] (w : ι → F) (x : F),
  QuotOfSize g w x → ht x ≤ G g * (1 + ∑ l, ht (w l))

def TangentQuot (G : ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (σ ν F : Type) [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν] [Field F]
    (ρ : ν → MvPolynomial (σ ⊕ ν) ℤ) (x : σ ⊕ ν → F) (v : σ → σ ⊕ ν → F), Fintype.card (σ ⊕ ν) ≤ g →
    (∀ i, Bounded g (ρ i)) → Tangent ρ x v → (∀ v', Tangent ρ x v' → v' = v) ∧ (∀ s l, QuotOfSize (G g) x (v s l)) ∧
      ∀ I, QuotOfSize (G g) x (tangentJac x v I)

def atSum (G : ℕ → ℕ) (g d : ℕ) : ℕ := G (g + d)

def baseBound (B integralCoordDegreeBound : ℕ → ℕ) (k : ℕ) : ℕ :=
  (k + 2) ^ (k + 2) + ∑ j ∈ Finset.range (k + 1), (B (integralCoordDegreeBound j) + 1) * (integralCoordDegreeBound j + 1)

def BaseOf : Prop := ∀ B integralCoordDegreeBound : ℕ → ℕ, CalcWith B → CalcOOf integralCoordDegreeBound →
  Good (baseBound B integralCoordDegreeBound) ∧ CalcOWith (baseBound B integralCoordDegreeBound)
def TangentQuotOf : Prop := ∀ G G', Lift G G' → TangentQuot G'
end AbcNumberFields.V.EffectiveHeightInequalities
