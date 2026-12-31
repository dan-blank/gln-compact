import AnabelianGeometry.ProPGrothendieckConjecture.ProSigmaFreeGroups.Statements
import AnabelianGeometry.ProPGrothendieckConjecture.ProSigmaSurfaceGroups.SurfaceGroupPresentation
import AnabelianGeometry.ProPGrothendieckConjecture.ProSigmaHomConjecture.KernelAndConstants
import AnabelianGeometry.ProPGrothendieckConjecture.FreeGroupTowers.CharacterTrivialOnInertia

noncomputable section
namespace ProPGrothendieck.ProSigmaFreeGroups
open AbsoluteGrothendieck IntermediateField CurvesBelowTowersStatements ProPGrothendieck.ProSigmaSurfaceGroups
open AbsoluteGrothendieck.L0 (Qb)

def curveGroupExtension (P : Set ℕ) (K Ω Q : Type) [Field K] [Field Ω] [Algebra K Ω] [Group Q] [TopologicalSpace Q] : Prop :=
  (∀ (U : OpenNormalSubgroup Q) q, q.Prime → q ∣ U.toSubgroup.index → q ∈ P) ∧
  ∃ (M : IntermediateField K Ω) (D : Set (ValuationSubring M)) (E : Type) (_ : Group E) (_ : TopologicalSpace E) (_ : IsTopologicalGroup E)
    (_ : T2Space E) (j : Q →* E) (i : (Ω ≃ₐ[M] Ω) →* E) (π : E →* (algebraicClosure K Ω ≃ₐ[K] algebraicClosure K Ω)),
    Cv M D ∧ (Continuous j ∧ Function.Injective j ∧ ∀ y, π y = 1 ↔ ∃ q, j q = y) ∧ (Continuous i ∧ Function.Surjective i) ∧
      (∀ s c, (π (i s) c : Ω) = s c) ∧ ∀ s, i s = 1 ↔ ∃ t ∈ NuS M D P, t.1 = s

theorem curveGroupExtensionExampleExists_iff (S : ∀ (_ : Set ℕ) (Q : Type) [Group Q] [TopologicalSpace Q], Prop) :
    (∀ P : Set ℕ, ∃ (K Ω Q : Type) (_ : Field K) (_ : NumberField K) (_ : Field Ω) (_ : Algebra K Ω) (_ : IsAlgClosed Ω) (_ : Group Q)
      (_ : TopologicalSpace Q) (_ : IsTopologicalGroup Q) (_ : CompactSpace Q) (_ : TotallyDisconnectedSpace Q),
      S P Q ∧ curveGroupExtension P K Ω Q) ↔ CurveGroupExtensionExampleExists S := by
  refine forall_congr' fun P => ⟨?_, ?_⟩
  · rintro ⟨K, Ω, Q, _, _, _, _, _, _, _, _, _, _, a, b, M, D, E, _, _, _, _, j, i, π, c, ⟨j1, j2, j3⟩, ⟨i1, i2⟩, i3, i4⟩
    exact ⟨K, Ω, Q, E, _, ‹_›, _, _, ‹_›, _, _, ‹_›, ‹_›, ‹_›, _, _, ‹_›, ‹_›, j, π, a, b, j1, j2, Subgroup.ext j3, M, D, i, c, i1, i2, i3,
      Subgroup.ext i4⟩
  · rintro ⟨K, Ω, Q, E, _, _, _, _, _, _, _, _, _, _, _, _, _, _, j, π, a, b, j1, j2, j3, M, D, i, c, i1, i2, i3, i4⟩
    exact ⟨K, Ω, Q, _, ‹_›, _, _, ‹_›, _, _, ‹_›, ‹_›, ‹_›, a, b, M, D, E, _, _, ‹_›, ‹_›, j, i, π, c,
      ⟨j1, j2, SetLike.ext_iff.1 j3⟩, ⟨i1, i2⟩, i3, SetLike.ext_iff.1 i4⟩

example : (∀ g : ℕ, 2 ≤ g → ∀ P : Set ℕ, ∃ (K Ω Q : Type) (_ : Field K) (_ : NumberField K) (_ : Field Ω) (_ : Algebra K Ω) (_ : IsAlgClosed Ω)
    (_ : Group Q) (_ : TopologicalSpace Q) (_ : IsTopologicalGroup Q) (_ : CompactSpace Q) (_ : TotallyDisconnectedSpace Q),
    (∃ a b : Fin g → Q, SfS P a b) ∧ curveGroupExtension P K Ω Q) ↔ SurfaceGroupExtensionExamples :=
  forall₂_congr fun g _ => curveGroupExtensionExampleExists_iff fun P Q _ _ => ∃ a b : Fin g → Q, SfS P a b
example : (∀ r : ℕ, 2 ≤ r → ∀ P : Set ℕ, ∃ (K Ω Q : Type) (_ : Field K) (_ : NumberField K) (_ : Field Ω) (_ : Algebra K Ω) (_ : IsAlgClosed Ω)
    (_ : Group Q) (_ : TopologicalSpace Q) (_ : IsTopologicalGroup Q) (_ : CompactSpace Q) (_ : TotallyDisconnectedSpace Q),
    (∃ a : Fin r → Q, FeS P a) ∧ curveGroupExtension P K Ω Q) ↔ FreeGroupExtensionExamples :=
  forall₂_congr fun r _ => curveGroupExtensionExampleExists_iff fun P Q _ _ => ∃ a : Fin r → Q, FeS P a
example : (∀ g : ℕ, ∃ (K Ω : Type) (_ : Field K) (_ : NumberField K) (_ : Field Ω) (_ : Algebra K Ω) (_ : IsAlgClosed Ω)
    (_ : CharZero (algebraicClosure K Ω)) (_ : IsAlgClosed (algebraicClosure K Ω)) (L : IntermediateField K Ω) (V : ValuationSubring Ω),
    Cv L ∅ ∧ IsFunctionFieldOfGenus (algebraicClosure K Ω) (GeometricFunctionField L) g ∧ IsPlaceTrivialOnConstants K V) ↔ MarkedCurvesOverNumberFieldsExist := by
  refine forall_congr' fun g => ⟨?_, ?_⟩
  · rintro ⟨K, Ω, _, _, _, _, _, _, _, L, V, ⟨a, b, c, d, -⟩, e, f⟩
    exact ⟨K, Ω, _, ‹_›, _, _, ‹_›, ‹_›, ‹_›, L, {V.comap (algebraMap L Ω)}, ⟨a, b, c, d, Set.finite_singleton _⟩, e, V, f, rfl⟩
  · rintro ⟨K, Ω, _, _, _, _, _, _, _, L, C, ⟨a, b, c, d, -⟩, e, V, f, -⟩
    exact ⟨K, Ω, _, ‹_›, _, _, ‹_›, ‹_›, ‹_›, L, V, ⟨a, b, c, d, Set.finite_empty⟩, e, f⟩

end ProPGrothendieck.ProSigmaFreeGroups
