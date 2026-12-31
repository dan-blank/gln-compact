import AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.DescentSteps

noncomputable section
namespace ProPGrothendieck.AbsoluteGenusZero
open ProPGrothendieck.CuspidalExtension ProPGrothendieck.SurfaceActionLimitTower IntermediateField
open ProPGrothendieck.MeasureValuedCocycles (Pf cy)
def DK : Prop := ∀ (p : ℕ) [Fact p.Prime] (k F P N : Type) [Field k] [CharZero k] [IsAlgClosed k] [Field F] [Algebra k F] [IsAlgClosed F] [Group P] [TopologicalSpace P] [Pf P] [Group N] [TopologicalSpace N]
  (M Y : IntermediateField k F) C (h : Ge M →* P) 𝓘 (i : N →* P), IsHyperbolicCurveProGroup p {p} 𝓘 M C h → Topology.IsOpenEmbedding i → M ≤ Y → (∀ s, h s ∈ i.range ↔ ∀ z ∈ Y, s.1 z = z) →
  Cv Y ∅ ∧ ∃ f : Ge Y →* N, Function.Surjective f ∧ (∀ (s : Ge Y) (s' : Ge M), (∀ z, s.1 z = s'.1 z) → i (f s) = h s') ∧ Set.BijOn (· ∘ f) (PadicComplexHoms p {x | i x ∈ ⋃₀ 𝓘}) (PadicComplexHoms p (MaxProPUnramifiedKernel Y ∅ p : Set (Ge Y)))
def MarkedGroupConstantExtension : Prop := ∀ (p : ℕ) [Fact p.Prime] (Ω Ω' F P : Type) [Field Ω] [IsAlgClosed Ω] [Field Ω'] [Algebra Ω Ω'] [IsAlgClosed Ω'] [Field F] [Algebra (PadicAlgCl p) F] [IsAlgClosed F]
  [Group P] [TopologicalSpace P] [Pf P] (ι : Ω →+* PadicAlgCl p) (J : Ω' →+* F) (M : IntermediateField Ω Ω') (M' : IntermediateField (PadicAlgCl p) F) C (h : Ge M →* P) 𝓘, p ≠ 2 →
  (∀ c, J (algebraMap Ω Ω' c) = algebraMap _ F (ι c)) → IsHyperbolicCurveProGroup p {p} 𝓘 M C h → Cv M' ∅ → M' = adjoin _ (J '' M) → ∃ (r : Ge M' →* Ge M) (C' : _), (∀ u z, J ((r u).1 z) = u.1 (J z)) ∧ IsHyperbolicCurveProGroup p {p} 𝓘 M' C' (h.comp r)
def PuncturedLineExample : Prop := ∀ (p : ℕ) [Fact p.Prime] (n : ℕ) (K Ω : Type) [Field K] [NumberField K] [Field Ω] [Algebra K Ω] [IsAlgClosure K Ω], p ≠ 2 → ∃ (P E : Type) (_ : Group P) (_ : TopologicalSpace P) (_ : Pf P)
  (_ : Group E) (_ : TopologicalSpace E) (_ : Pf E) (X : Mx (cy p K Ω) 0 (n + 3) P E), IsHyperbolicCurveArithmeticGroup p {p} (CuspidalInertiaGroups X.S) X.j.toMonoidHom X.π.toMonoidHom
end ProPGrothendieck.AbsoluteGenusZero
