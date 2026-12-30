module
public import AbcConjecture.NumberFields.Syzygy.AlgebraicFunctionRings
public import AbcConjecture.NumberFields.ThetaHeights.GradedThetaFamily.Family
public import AbcConjecture.NumberFields.ThetaHeights.ThetaCone.Presentation
public import AbcConjecture.NumberFields.ThetaHeights.Statements.FaltingsHeight

@[expose] public section

noncomputable section
namespace AbcNumberFields.ThetaHeights.ThetaConeExplicit
open MvPolynomial AbcNumberFields.V.EffectiveHeightInequalities AbcNumberFields.Syzygy AbcNumberFields.Projective Fintype
open scoped Nat

variable {g M : ℕ}

def IsPair (P : ThetaPresentation g M) (σ₀ : Characteristic g 2 → Characteristic g M)
    (n₂ : (Characteristic g 2 → Characteristic g M) → ℤ) : Prop :=
  IsParityTransversal σ₀ ∧ (∀ σ, n₂ σ ≠ 0 → IsParityTransversal σ) ∧ (transversalElement M σ₀).1 ≠ 0 ∧
    chiCombinationForm M n₂ ≠ 0 ∧ ∀ x₁ x₂ : P.ring,
      (x₁ : BaseField g) = algebraMap (BaseRing g) (BaseField g) (transversalElement M σ₀).1 →
      (x₂ : BaseField g) = algebraMap (BaseRing g) (BaseField g) (chiCombinationForm M n₂) →
      IsSMulRegular (P.ring ⧸ Ideal.span {x₁}) (Ideal.Quotient.mk (Ideal.span {x₁}) x₂)

def GoodLevel (g M : ℕ) : Prop := 2 ≤ g ∧ 0 < M ∧ 4 ∣ M ∧ ModularFinite g M ∧ ModularTranscendence g M ∧
  ModularGraded g M ∧ ModularRational g M ∧ TransversalRadical g M ∧
    ∀ P : ThetaPresentation g M, ∃ σ₀ n₂, IsPair P σ₀ n₂

def SizedIn {K ι : Type} [Field K] [CharZero K] [Fintype ι] (s : ℕ) (w : ι → K) : Prop :=
  ∃ (τ : Type) (_ : Fintype τ) (y : τ → K) (h : AlgebraicIndependent ℚ y), (Based.mk K τ y h).Fam s w

def letters (T : ThetaCone g M) : (T.cone.θ ⊕ T.cone.η) ⊕ Characteristic g M → TotalField g :=
  Sum.elim (fun l => baseFieldMap g (T.ρ (X l))) (familyCoordinate M)

def functions (g M : ℕ) :
    Option (Characteristic g M ⊕ Frame g M ⊕ (Fin g → Characteristic g M)) ⊕ Characteristic g M → TotalField g :=
  Sum.elim (fun o => baseElement g (o.elim (algebraMap ℂ _ (levelRoot M))
    (Sum.elim (thetaNull M) (Sum.elim (frameForm M) (gradientForm M))))) (familyCoordinate M)

structure PresentationSized (P : ThetaPresentation g M) (s : ℕ) : Prop where
  level : g + M ≤ s
  sized : SizedIn s (Sum.elim (fun l => baseFieldMap g (P.allGen l)) (functions g M))
  weight : ∀ y, P.wt y ≤ s
  integral : ∀ y, ∃ q : Polynomial (MvPolynomial (Characteristic g M) ℤ), q.Monic ∧ BoundedPoly s q ∧
    q.eval₂ (rename Sum.inl).toRingHom (X (.inr y) : MvPolynomial P.Index ℤ) ∈ P.ideal
  forms : ∃ n : ℕ, 0 < n ∧ n ≤ s ∧
    (∀ f, ∃ y, P.gen y = n * algebraMap (BaseRing g) (BaseField g) (frameForm M f)) ∧
    ∀ E, ∃ y, P.gen y = n * algebraMap (BaseRing g) (BaseField g) (gradientForm M E)

structure ConeSized (T : ThetaCone g M) (s : ℕ) : Prop where
  level : g + M + card (Frame g M) ≤ s
  sized : SizedIn s (letters T)
  weight : ∀ y, T.cone.wt y ≤ s
  numbers : T.c ≤ s ∧ T.r ≤ s ∧ T.Φ.natDegree ≤ s ∧ card T.cone.A ≤ s ∧ T.N₀ ∣ s.factorial
  forms : (∀ f, Bounded s (T.cone.W f)) ∧ (∀ E, Bounded s (T.D E)) ∧ (∀ k, Bounded s (T.ch k)) ∧ Bounded s T.root
  charts : ∃ f : Fin s → MvPolynomial (T.cone.θ ⊕ T.cone.η) ℤ,
    (∀ j, f j ∈ T.cone.I ∧ Bounded s (f j) ∧ ∃ d, (f j).IsWeightedHomogeneous T.cone.weight d) ∧
    (∀ F ∈ T.cone.I, ∃ a : ℕ, s.factorial ^ a • F ∈ Ideal.span (Set.range f)) ∧
    (∀ y, ∃ q : Polynomial (MvPolynomial T.cone.θ ℤ), q.Monic ∧ BoundedPoly s q ∧
      q.eval₂ (rename Sum.inl).toRingHom (X (.inr y)) ∈ Ideal.span (Set.range f)) ∧
    ∀ α, (∀ i, T.cone.eqn α i ∈ Set.range f) ∧ ∃ (n : ℕ) (Δ : MvPolynomial (T.cone.θ ⊕ T.cone.η) ℤ),
      (∃ a, n ∣ s.factorial ^ a) ∧ T.cone.Δ α = n • Δ ∧ Bounded s Δ ∧
      (Matrix.of fun i j : T.cone.bound α => pderiv (j : T.cone.θ ⊕ T.cone.η) (T.cone.eqn α i)).det ∣ Δ ∧
      ∀ j, Δ * f j ∈ Ideal.span (Set.range (T.cone.eqn α))

variable (G : ℕ → ℕ)

def Presentation : Prop := ∀ g M s, GoodLevel g M → g + M ≤ s → SizedIn s (functions g M) →
  ∃ P : ThetaPresentation g M, PresentationSized P (G s)

def Family : Prop := ∀ g M s (T : ThetaCone g M), GoodLevel g M → ConeSized T s →
  ∃ (N : ℕ) (F : GradedFamily T.cone.coordRing (TotalField g) g), T.N₀ ∣ N ∧ N ∣ (G s)! ∧ F.bad ∣ (G s)! ∧
    F.rank ≤ G s ∧ F.formDegree ≤ G s ∧ card F.Coordinate ≤ s ∧ (∀ a, ∃ c, F.coord a = familyCoordinate M c) ∧
    Nonempty (T.IsFamily N F)

end AbcNumberFields.ThetaHeights.ThetaConeExplicit
