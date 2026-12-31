module
public import AbcConjecture.NumberFields.Vojta.Effective.GenericPoint.Statement
public import AbcConjecture.NumberFields.Vojta.GaussMap.Statement

@[expose] public section

noncomputable section
namespace AbcNumberFields.V.EffectiveHeightInequalities.FrameVojtaInequalities
open AbcVojtaHyperbolicity NumberField Height MvPolynomial Module AbcNumberFields.V.EffectiveHeightInequalities.Field AbcNumberFields.V.Gauss AbcNumberFields.V.Charts
open Fintype (card)
variable (G : ℕ → ℕ)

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

def DualTo (P : Pair) (T : Fin P.n → Fin (P.M + 1)) : Prop := ∀ i j, P.der j (P.x (T i)) = if i = j then 1 else 0

def PlacesBoundWithOf : Prop := ∀ G G', Lift G G' → PlacesBoundWith G'
def HomogeniseOf : Prop := ∀ G G', Lift G G' → Homogenise G'
end AbcNumberFields.V.EffectiveHeightInequalities.FrameVojtaInequalities
