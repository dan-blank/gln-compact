import AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPCurveGroup.Defs

namespace AbsoluteGrothendieck.CurveFundamentalGroupGenerators
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch Polynomial
noncomputable section

section
variable {k : Type} [Field k] {M : Type} [Field M] [Algebra k M] {Ω : Type} [Field Ω] [Algebra M Ω]
def InAll (S : Finset (Place k M)) (γ : Ω ≃ₐ[M] Ω) : Prop := ∀ N : Subgroup (Ω ≃ₐ[M] Ω), N.Normal →
  IsOpen (N : Set (Ω ≃ₐ[M] Ω)) →
  (∀ (V : Place k M) (O : ValuationSubring Ω) (δ : Ω ≃ₐ[M] Ω), V ∉ S → CurveSurfaceGroup.Ine V O δ → δ ∈ N) → γ ∈ N
end

def Keeps {k K L : Type} [Field k] [Field K] [Field L] [Algebra k L] [Algebra K L] (δ : L ≃ₐ[K] L) (V : Place k L) :
    Prop := ∀ z : L, z ∈ V.1 ↔ δ z ∈ V.1

def PuncturedCurveGeneratorBound : Prop := ∀ (k : Type) [Field k] [CharZero k] [IsAlgClosed k] (M : Type) [Field M] [Algebra (RatFunc k) M]
    [FiniteDimensional (RatFunc k) M] [Algebra k M] [IsScalarTower k (RatFunc k) M]
    (Ω : Type) [Field Ω] [Algebra M Ω] [IsAlgClosure M Ω] (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F]
    [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F]
    (π : (Ω ≃ₐ[M] Ω) →* F) (S : Finset (Place k M)), Cardinal.mk k = Cardinal.continuum → S.Nonempty →
    Continuous π → Function.Surjective π → (∀ γ : Ω ≃ₐ[M] Ω, InAll S γ → π γ = 1) →
    ∃ y : Fin (2 * gen k M + S.card - 1) → F, (Subgroup.closure (Set.range y)).topologicalClosure = ⊤
def FundamentalGroupExists : Prop := ∀ (k : Type) [Field k] (M : Type) [Field M] [CharZero M] [Algebra k M]
    (Ω : Type) [Field Ω] [Algebra M Ω] [IsAlgClosure M Ω] (S : Finset (Place k M)),
    ∃ (F : Type) (_ : Group F) (_ : TopologicalSpace F) (_ : IsTopologicalGroup F) (_ : CompactSpace F)
      (_ : T2Space F) (_ : TotallyDisconnectedSpace F) (π : (Ω ≃ₐ[M] Ω) →* F),
      Continuous π ∧ Function.Surjective π ∧ ∀ γ : Ω ≃ₐ[M] Ω, π γ = 1 ↔ InAll S γ
def PadicAlgClCardContinuum : Prop := ∀ (p : ℕ) [Fact p.Prime], Cardinal.mk (PadicAlgCl p) = Cardinal.continuum

end
end AbsoluteGrothendieck.CurveFundamentalGroupGenerators
