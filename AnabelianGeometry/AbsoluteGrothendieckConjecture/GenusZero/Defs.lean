import AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorOnFunctions.Statement
namespace AbsoluteGrothendieck.L0
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.MagnusFoxCusps
noncomputable section
variable (p : ℕ) [Fact p.Prime]
abbrev Qb : Type := PadicAlgCl p
abbrev RatFuncAlgClosure : Type := AlgebraicClosure (RatFunc (Qb p))
abbrev RatFuncAbsGaloisGroup : Type := RatFuncAlgClosure p ≃ₐ[RatFunc (Qb p)] RatFuncAlgClosure p
def tt : RatFuncAlgClosure p := algebraMap (RatFunc (Qb p)) (RatFuncAlgClosure p) RatFunc.X
def cst (c : Qb p) : RatFuncAlgClosure p := algebraMap (RatFunc (Qb p)) (RatFuncAlgClosure p) (RatFunc.C c)
def un : Option (Qb p) → RatFuncAlgClosure p
  | some a => tt p - cst p a
  | none => (tt p)⁻¹
def IsPlaceOverPoint₃ (O : ValuationSubring (RatFuncAlgClosure p)) (d : Option (Qb p)) : Prop :=
  (∀ c, cst p c ∈ O) ∧ O.valuation (un p d) < 1
def Ine (O : ValuationSubring (RatFuncAlgClosure p)) (γ : RatFuncAbsGaloisGroup p) : Prop := ∀ z, z ∈ O ↔ γ z ∈ O
def FixesMaxProPUnramifiedOutside₂ (D : Set (Option (Qb p))) (γ : RatFuncAbsGaloisGroup p) : Prop := ∀ N : Subgroup (RatFuncAbsGaloisGroup p), N.Normal → IsOpen (N : Set (RatFuncAbsGaloisGroup p)) →
  (∃ k, N.index = p ^ k) → (∀ d ∉ D, ∀ O, IsPlaceOverPoint₃ p O d → ∀ δ, Ine p O δ → δ ∈ N) → γ ∈ N
def KummerGeneratorsStatement : Prop := ∀ (n : ℕ) (d : Fin (n + 1) → Option (Qb p)) (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F] (b : Fin n → (⊤ : Subgroup F))
    (π : RatFuncAbsGaloisGroup p →* F), Function.Injective d → ProP p F → FreeSys p ⊤ n b → Continuous π → Function.Surjective π →
    (∀ γ, FixesMaxProPUnramifiedOutside₂ p (Set.range d) γ → π γ = 1) → ∀ γ, π γ = 1 → FixesMaxProPUnramifiedOutside₂ p (Set.range d) γ
end
end AbsoluteGrothendieck.L0
