import AnabelianGeometry.ProPGrothendieckConjecture.Birational.RootFixingStatements

noncomputable section
namespace ProPGrothendieck.Birational₂
open Subgroup IntermediateField
def IsSubnormalUpToFiniteIndex {G : Type} [Group G] [TopologicalSpace G] : ℕ → Subgroup G → Prop
  | 0 => fun B => B = ⊤
  | n + 1 => fun B => IsClosed (B : Set G) ∧ ∃ A, B ≤ A ∧ (B.relIndex A ≠ 0 ∨ (B.subgroupOf A).Normal) ∧ IsSubnormalUpToFiniteIndex n A
def Ba (l : ℕ) [Fact l.Prime] (k : Type) [Field k] : Prop := Nonempty (k ≃+* ℚ) ∨ Nonempty (k ≃+* ℚ_[l])
def ConjugateKummerClassSpan (l : ℕ) [Fact l.Prime] {F Ω : Type} [Field F] [Field Ω] [Algebra F Ω] (f : (Ω ≃ₐ[F] Ω) → Ω → ℚ_[l]) {M : IntermediateField F Ω} (a : M) (B : Subgroup (Ω ≃ₐ[F] Ω)) : Submodule ℚ_[l] ((M ≃ₐ[F] M) → ℚ_[l]) :=
  Submodule.span _ {v | ∃ g ∈ B, g ∈ M.fixingSubgroup ∧ FixesPowerRootsOfUnity l g ∧ v = fun σ => f g (σ a)}
def ForAllFiniteSubextensions (T : ∀ (l : ℕ) [Fact l.Prime] (F Ω : Type) [Field F] [Field Ω] [Algebra F Ω], ((Ω ≃ₐ[F] Ω) → Ω → ℚ_[l]) → IntermediateField F Ω → Prop) : Prop :=
  ForAllKummerCharacters fun l _ F Ω _ _ _ f => ∀ (M : IntermediateField F Ω) [FiniteDimensional F M] [IsGalois F M], T l F Ω f M
def K0 : Prop := ForAllFiniteSubextensions fun l _ F _ _ _ _ f M => Ba l F → ∃ a : M, a ≠ 0 ∧ ConjugateKummerClassSpan l f a ⊤ = ⊤
def TowerGivesGroupChain : Prop := ∀ (k L Ω : Type) [Field k] [CharZero k] [Field L] [Field Ω] [Algebra L Ω] [IsAlgClosure L Ω] (n : ℕ), IsGaloisOrFiniteTower k n L →
  ∃ (_ : Algebra k L) (_ : Algebra k Ω) (_ : IsScalarTower k L Ω), Algebra.IsAlgebraic k L ∧ IsSubnormalUpToFiniteIndex (n + 1) (IsScalarTower.toAlgHom k L Ω).fieldRange.fixingSubgroup
section
variable (X : Fd) (U : Finset X.Ω)
def Fd.IsAlgebraicOverAdjoin (x : X.Ω) : Prop := IsAlgebraic (adjoin X.L (U : Set X.Ω)) x
def Fd.HasOpenImageInClosureGroup (D : Subgroup X.G) : Prop := ∃ S : Finset X.Ω, (∀ x ∈ S, X.IsAlgebraicOverAdjoin U x) ∧ ∀ σ : X.Ω ≃ₐ[X.L] X.Ω, (∀ x ∈ U, σ x = x) → (∀ x ∈ S, σ x = x) → ∃ g ∈ D, ∀ x, X.IsAlgebraicOverAdjoin U x → g x = σ x
def Fd.IsTranscendenceBasisValuation (V : ValuationSubring X.Ω) {j : ℕ} (t : Fin j → X.Ω) : Prop := (∀ x, X.IsAlgebraicOverAdjoin U x → x ∈ V) ∧ IsMulIndependentModulo t (V.valuation · = 1) ∧ Algebra.IsAlgebraic (adjoin X.L (U ∪ Set.range t)) X.Ω
def Fd.HasTowerConstantField (l : ℕ) [Fact l.Prime] (n : ℕ) : Prop := ¬ IsAlgClosed X.L ∧ (IsGaloisOrFiniteTower ℚ n X.L ∨ IsGaloisOrFiniteTower ℚ_[l] n X.L)
end
def NormalSubgroupsOfOpenImage : Prop := ∀ (l n : ℕ) [Fact l.Prime] (X : Fd) (D N : Subgroup X.G), X.HasTowerConstantField l n → IsClosed (D : Set X.G) → X.HasOpenImageInClosureGroup ∅ D → ¬ D ≤ Ge X.F ∧ (N ≤ D → IsClosed (N : Set X.G) → (N.subgroupOf D).Normal → ¬ N ≤ Ge X.F →
  (∃ S ≤ N, IsClosed (S : Set X.G) ∧ (∀ g ∈ S, IsProLElement₂ l g) ∧ ∃ g ∈ S, ∃ h ∈ S, g * h * g⁻¹ * h⁻¹ ∉ Ge X.F) ∧
  ∀ T : Finset X.G, (T : Set X.G) ⊆ N → N ≤ (Ge X.F ⊔ Subgroup.closure T).topologicalClosure → ¬ IsGaloisOrFiniteTower ℚ n X.L ∧ IsGaloisOrFiniteTower ℚ_[l] 0 X.L)
def AV (T : ∀ X : Fd, Finset X.Ω → ValuationSubring X.Ω → ∀ j, (Fin j → X.Ω) → Prop) : Prop := ∀ (X : Fd) U V j (t : Fin j → X.Ω), X.IsTranscendenceBasisValuation U V t → T X U V j t
def ResidueFieldValueGroupDimension : Prop := AV fun X U V j t => (∀ x ∈ V, ∃ c, X.IsAlgebraicOverAdjoin U c ∧ V.valuation (x - c) < 1) ∧ (∀ x ≠ 0, ∃ n > 0, ∃ c : Fin j → ℤ, V.valuation (x ^ n) = V.valuation (∏ i, t i ^ c i)) ∧
  X.d = Algebra.trdeg X.L (adjoin X.L (U : Set X.Ω)) + j
def TameInertiaConjugation : Prop := ForAllPrimesAndFieldExtensions fun _ _ F Ω _ _ _ => ∀ (V : ValuationSubring Ω) (d y : Ω ≃ₐ[F] Ω), (∀ c : ℚ, (c : Ω) ∈ V) → PreservesValuationSubring₂ V d → IsInertiaElement₃ V y →
  d * y * d⁻¹ ∈ (zpowers y).topologicalClosure ∧ ((∀ z, IsOfFinOrder z → d z = z) → Commute d y)
def ValuationPreservingExtension : Prop := ∀ (Ω : Type) [Field Ω] [CharZero Ω] [IsAlgClosed Ω] (E : Subfield Ω) [Algebra.IsAlgebraic E Ω] (V : ValuationSubring Ω) (σ : Ω ≃+* Ω), (∀ x, σ x ∈ E ↔ x ∈ E) → (∀ x ∈ E, σ x ∈ V ↔ x ∈ V) →
  ∃ τ : Ω ≃+* Ω, PreservesValuationSubring₂ V τ ∧ ∀ x ∈ E, τ x = σ x
def DecompositionGroupOpenImage : Prop := AV fun X U V _ _ => X.HasOpenImageInClosureGroup U (V.decompositionSubgroup X.F) ∧ X.HasOpenImageInClosureGroup ∅ (V.decompositionSubgroup X.F)
def ValuationRefinementAndExistence : Prop := (AV fun X U V _ _ => ∀ U' ⊆ U, ∃ (W : _) (j : ℕ) (t : Fin j → X.Ω), W ≤ V ∧ X.IsTranscendenceBasisValuation U' W t) ∧ ∀ (X : Fd) x, Transcendental X.L x → ∃ U V, X.IsTranscendenceBasisValuation U V ![x]
def ExistsValuationGroupData : Prop := AV fun X _ V j _ => ∀ (l n : ℕ) [Fact l.Prime], X.HasTowerConstantField l n → ∃ (S : _) (y : Fin j → X.G), Fr l (V.decompositionSubgroup X.F) S y ∧ ¬ S ≤ Ge X.F ∧ ∀ a ≠ 0, (∀ i, IterateFixesPowerRoots l (y i) a) ↔ V.valuation a = 1
def Z0 : Prop := ∀ (X : Fd) (c : X.Ω ≃+* X.Ω) (S : Finset X.Ω), (∀ g ∈ Ge X.F, (∀ x ∈ S, g x = x) → ∀ x, c (g x) = g (c x)) → c = 1
end ProPGrothendieck.Birational₂
