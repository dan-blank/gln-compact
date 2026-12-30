module
public import AbcConjecture.NumberFields.Vojta.Effective.GenericPoint.Statement
public import AbcConjecture.NumberFields.Vojta.GaussMap.Statement

@[expose] public section

noncomputable section
namespace AbcNumberFields.V.EffectiveHeightInequalities.FrameVojtaInequalities
open AbcVojtaHyperbolicity NumberField Height MvPolynomial Module AbcNumberFields.V.EffectiveHeightInequalities.Field AbcNumberFields.V.Gauss AbcNumberFields.V.Charts
open Fintype (card)
variable (G : ℕ → ℕ)

def QuotFramesWith : Prop :=
  ∀ (g : ℕ) (σ ν κ : Type) [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν] [Fintype κ]
    (ρ : ν → MvPolynomial (σ ⊕ ν) ℤ) (p q : κ → MvPolynomial (σ ⊕ ν) ℤ), card (σ ⊕ ν) + card κ ≤ g →
    (∀ i, Bounded g (ρ i)) → (∀ k, Bounded g (p k) ∧ Bounded g (q k)) →
    ∀ (F : Type) [Field F] [NumberField F] (x : σ ⊕ ν → F) (v : σ → σ ⊕ ν → F) (u : κ → F) (v' : σ → κ → F),
      Tangent ρ x v → (∀ k, aeval x (q k) ≠ 0 ∧ aeval x (q k) * u k = aeval x (p k)) →
      (∀ s k, aeval x (q k) * v' s k = ∑ l, v s l * (aeval x (pderiv l (p k)) - aeval x (pderiv l (q k)) * u k)) →
      Exceptional (G g) (x ∘ .inl) ∨ ∀ (a : InfinitePlace F → σ → κ) (b : FinitePlace F → σ → κ),
        (∀ w, tangentJac u v' (a w) ≠ 0) → (∀ w, tangentJac u v' (b w) ≠ 0) →
        frameSum (tangentJac u v') (fun I s => u (I s)) a b ≤ (1 / (g + 1) : ℝ) * ∑ l, logHeight₁ (x l) +
          G (g + finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|)

def PlacesBoundWith : Prop := ∀ (S : System) (lead : S.B → S.σ), S.IsLead lead →
  ∀ (F : Type) [Field F] [NumberField F] (x : S.σ ⊕ S.ν → F) (v : S.σ → S.σ ⊕ S.ν → F), S.Hyp x v →
    S.NormalAt lead x → ∃ (a : InfinitePlace F → S.Frame) (b : FinitePlace F → S.Frame),
      (∀ w, S.frameJac lead x v (a w) ≠ 0) ∧ (∀ w, S.frameJac lead x v (b w) ≠ 0) ∧
      logHeight (S.plucker v) ≤ frameSum (S.frameJac lead x v) (S.frameU lead x) a b +
        ∑ s, GaussHyp.blockHeight S.β x (S.β (.inl s)) + G (card (S.σ ⊕ S.ν)) * finrank ℚ F

def Homogenise : Prop := ∀ (S : System) (lead : S.B → S.σ) (g : ℕ), S.IsLead lead → card S.σ ≤ g →
  ∀ (F : Type) [Field F] (x : S.σ ⊕ S.ν → F), S.NormalAt lead x →
    (Exceptional g fun t : S.Free lead => x (.inl t)) → S.Exceptional (G g) x

def NormalBoundWith : Prop := ∀ (S : System) (lead : S.B → S.σ) (n : ℕ), S.IsLead lead → card (S.σ ⊕ S.ν) ≤ n →
  (∀ i, GaussHyp.Small S.β n (S.ρ i)) → S.NormalBound lead (1 / (n + 1)) (G n) fun d => G (n + d)

def NormalKeeps : Prop := ∀ (S : System) (ε : ℝ) (e : ℕ) (C : ℕ → ℝ), 0 < ε → 1 ≤ e → (∀ d, 0 ≤ C d) →
  (∀ lead, S.IsLead lead → S.NormalBound lead ε e C) → S.Bound ε e C

def DualTo (P : Pair) (T : Fin P.n → Fin (P.M + 1)) : Prop := ∀ i j, P.der j (P.x (T i)) = if i = j then 1 else 0

def VojtaDualWith : Prop :=
  ∀ (g : ℕ) (P : Pair) (T : Fin P.n → Fin (P.M + 1)) (m k N : ℕ) (f : Fin N → P.K) (𝒞 : Charts.Cover P m k f)
    (p : Fin N → MvPolynomial (Fin (P.M + 1)) ℤ) (q : P.K), DualTo P T → PairBounded g P T → CoverBounded g 𝒞 →
    (∀ i, Bounded g (p i)) → (∀ i, q * f i = aeval P.x (p i)) →
    ∀ (F : Type) [Field F] [NumberField F] (y : Fin (P.M + 1) → F), Specialises P.x y → Exceptional (G g) (y ∘ T) ∨
      logHeight (fun i => aeval y (p i)) / finrank ℚ F ≤ m * P.truncCount y + (k + 1 / (g + 1) : ℝ) *
        (logHeight y / finrank ℚ F) + G (g + finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|)

def PlacesBoundWithOf : Prop := ∀ G G', Lift G G' → PlacesBoundWith G'
def HomogeniseOf : Prop := ∀ G G', Lift G G' → Homogenise G'
def NormalBoundWithOf : Prop := BlocksWithoutFree → ∀ G G', Lift G G' → QuotFramesWith G → PlacesBoundWith G →
  Homogenise G → NormalBoundWith G'
def GaussWithOf : Prop := NormalKeeps → ∀ G G', Lift G G' → NormalBoundWith G → GaussHyp.GaussWith G' (atSum G')
end AbcNumberFields.V.EffectiveHeightInequalities.FrameVojtaInequalities
