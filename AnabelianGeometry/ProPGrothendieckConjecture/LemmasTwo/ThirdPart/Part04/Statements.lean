import AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Part11.Assembly.Part01
import AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.ThirdPart.Part03.Part01

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.ProPCurves.I
open Function Module IntermediateField ProPGrothendieck.AbsoluteGenusZero
open ProPGrothendieck.MeasureValuedCocycles (Pf)
def ForallOrbitFibration (R : ∀ (G Y B : Type) [Group G] [TopologicalSpace G] [TopologicalSpace Y] [TopologicalSpace B] [MulAction G Y], (Y → B) → Set B → Prop) : Prop := ∀ (G Y B : Type) [Group G] [TopologicalSpace G] [Pf G] [TopologicalSpace Y] [CompactSpace Y] [T2Space Y]
  [TopologicalSpace B] [T2Space B] [MulAction G Y] [ContinuousSMul G Y] (π : Y → B) (U : Set B), Continuous π → Surjective π → (∀ y y', π y = π y' ↔ ∃ g : G, g • y = y') → (∀ (g : G) y, π y ∈ U → g • y = y → g = 1) → R G Y B π U
def LiftsExist₂ : Prop := ForallOrbitFibration fun G Y B _ _ _ _ _ π U => ∀ (A : Type) [TopologicalSpace A], (∀ [PreconnectedSpace A] (s s' : A → Y), Continuous s → Continuous s' → π ∘ s = π ∘ s' → (∀ a, π (s a) ∈ U) → ∃ g : G, ∀ a, g • s a = s' a) ∧
  ∀ [SimplyConnectedSpace A] [LocallyPathConnectedSpace A] (f : A → B), Continuous f → (∀ a, f a ∈ U) → ∃ s, Continuous s ∧ π ∘ s = f
def OneLoopForEachPoint : Prop := ForallOrbitFibration fun G Y B _ _ _ _ _ π U => ∀ (i : ℂ → B) (S : Finset ℂ), Topology.IsOpenEmbedding i → U = i '' Sᶜ → ∀ y, ∃ g : S → G, (∀ a : S, ∃ z, π z = i a ∧ g a • z = z) ∧ ∀ h : G, JoinedIn (π ⁻¹' U) y (h • y) → h ∈ Subgroup.closure (Set.range g)
def ClassesExtendFromDenseGroup : Prop := ∀ (G : Type) [Group G] [TopologicalSpace G] [Pf G] (D : Subgroup G) (O : OpenSubgroup G) (l : ℕ) [Fact l.Prime] (w : G → ℂ_[l]), D.FG → Dense (D : Set G) →
  (∀ (Q : Type) [Group Q] [Finite Q] (φ : D →* Q), ∃ t : G →* Q, IsLocallyConstant t ∧ ∀ d : D, t d = φ d) → (∀ x ∈ D ⊓ O, ∀ y ∈ D ⊓ O, w (x * y) = w x + w y) → ∃ v ∈ AbsoluteGenusZero.PadicComplexHoms l (∅ : Set O), ∀ x : O, x.1 ∈ D → v x = w x
section
variable {k F : Type} [Field k] [Field F] [Algebra k F]
def InertiaOverPoint (t : F) (a : k) (V : ValuationSubring F) : Set (F ≃ₐ[k⟮t⟯] F) := {s | IsPlaceTrivialOnConstants k V ∧ V.valuation (t - algebraMap k F a) < 1 ∧ ∀ x ∈ V, V.valuation (s x - x) < 1}
def PathJoinedEmbeddings (ι : k →+* ℂ) : (F → ℂ) → (F → ℂ) → Prop := JoinedIn {f | ∃ φ : F →+* ℂ, ⇑φ = f ∧ φ.comp (algebraMap k F) = ι}
end
def ForallComplexEmbeddedCurve (R : ∀ (k F : Type) [Field k] [Field F] [Algebra k F], (k →+* ℂ) → Prop) : Prop := ∀ (k F : Type) [Field k] [IsAlgClosed k] [Countable k] [Field F] [Algebra k F] [IsAlgClosed F] ι, R k F ι
def PuncturedLineGroupFree : Prop := ForallComplexEmbeddedCurve fun k F _ _ _ _ => ∀ (t : F) (S : Finset k), Transcendental k t → Algebra.IsAlgebraic k⟮t⟯ F → ∃ (H : Type) (_ : Group H) (_ : TopologicalSpace H) (_ : Pf H) (ρ : (F ≃ₐ[k⟮t⟯] F) →* H) (x : S → H), Continuous ρ ∧ Surjective ρ ∧
  (∀ γ, ρ γ = 1 ↔ ∀ N : OpenNormalSubgroup _, (∀ a ∉ S, ∀ V, InertiaOverPoint t a V ⊆ N) → γ ∈ N) ∧ (∀ (Q : Type) [Group Q] [Finite Q] (ξ : S → Q), ∃! f : H →* Q, IsLocallyConstant f ∧ f ∘ x = ξ) ∧
    ∀ a ∈ S, ∃ V, ∃ y : H, ρ '' InertiaOverPoint t a V = closure (Subgroup.zpowers y)
def ComplexCurvesConnected : Prop := ForallComplexEmbeddedCurve fun k F _ _ _ ι => ∀ C : IntermediateField k F, Cv C ∅ → (∃ P : F → ℂ, PathJoinedEmbeddings ι P P) ∧ ∀ (P Q : F → ℂ) (U : OpenSubgroup (Ge C)), PathJoinedEmbeddings ι P P → PathJoinedEmbeddings ι Q Q → ∃ u ∈ U, PathJoinedEmbeddings ι Q (P ∘ u.1)
def ClassesTransferBetweenPrimes : Prop := ForallComplexEmbeddedCurve fun k F _ _ _ ι => ∀ (C : IntermediateField k F) (l m : ℕ) [Fact l.Prime] [Fact m.Prime] (μ : ℂ_[l] →+ ℂ_[m]), Cv C ∅ → ∀ v ∈ AbsoluteGenusZero.PadicComplexHoms l (MaxProPUnramifiedKernel C ∅ l : Set (Ge C)), ∃ w ∈ AbsoluteGenusZero.PadicComplexHoms m (MaxProPUnramifiedKernel C ∅ m : Set (Ge C)), ∀ P (u : Ge C), PathJoinedEmbeddings ι P (P ∘ u.1) → w u = μ (v u)
end ProPGrothendieck.MotivicMarkedExtensions.ProPCurves.I
