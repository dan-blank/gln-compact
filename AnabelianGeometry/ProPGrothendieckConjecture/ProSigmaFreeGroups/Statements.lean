import AnabelianGeometry.ProPGrothendieckConjecture.ProSigmaFreeGroups
import AnabelianGeometry.ProPGrothendieckConjecture.FreeGroupTowers.FreeProPSchreier
import AnabelianGeometry.ProPGrothendieckConjecture.MarkedGroups.GoodOverCusps
import AnabelianGeometry.ProPGrothendieckConjecture.FreeGroupTowers.BranchPointsConstantExtension
import AnabelianGeometry.ProPGrothendieckConjecture.FreeGroupTowers.FreeQuotientRank
import AnabelianGeometry.ProPGrothendieckConjecture.FreeQuotientExamples.PuncturedLine
import AnabelianGeometry.ProPGrothendieckConjecture.FreeGroupTowers.DeepLevelWeights
import AnabelianGeometry.ProPGrothendieckConjecture.Part07.Part01
import AnabelianGeometry.ProPGrothendieckConjecture.ProSigmaSurfaceGroups.LevelProPQuotients
import AnabelianGeometry.ProPGrothendieckConjecture.ProSigmaSurfaceGroups.LevelCurveFamily
import AnabelianGeometry.ProPGrothendieckConjecture.ProSigmaSurfaceGroups.LargestProPQuotient
import AnabelianGeometry.ProPGrothendieckConjecture.ProSigmaSurfaceGroups.LargestSurfaceQuotient

noncomputable section
namespace ProPGrothendieck.ProSigmaFreeGroups
open AbsoluteGrothendieck AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.SecondMomentDistributions IntermediateField ProPGrothendieck.FreeGroupTowers
open AbsoluteGrothendieck.L0 (Qb)
def aLV : Prop := ∀ (p : ℕ) [Fact p.Prime] (P : Set ℕ)
  (Q : Type) [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q] [T2Space Q] [TotallyDisconnectedSpace Q]
  (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F] (r : ℕ), FreeLevelProPQuotients p P Q F r
def aGK : Prop := ∀ (p : ℕ) [Fact p.Prime] (P : Set ℕ)
  (Q : Type) [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q] [T2Space Q] [TotallyDisconnectedSpace Q] (r : ℕ), ProSigmaFreeGroups.ProSigmaFreeQuotientCusps p P Q r
def FeP (P : Set ℕ) {Q : Type} [Group Q] [TopologicalSpace Q] {r : ℕ} (a : Fin r → Q) : Prop := ∀ (G : Type) [Group G] [Finite G],
  (∀ q, q.Prime → q ∣ Nat.card G → q ∈ P) → ∀ α : Fin r → G, ∃! t : Q →* G, IsLocallyConstant t ∧ t ∘ a = α
def OpenCurveProPFree : Prop := ACv fun K Ω _ _ _ _ _ L C => ∀ (p : ℕ) [Fact p.Prime] (P : Set ℕ) (n r : ℕ) (S : Finset (Place (algebraicClosure K Ω) (CurvesBelowTowersStatements.GeometricFunctionField L))),
  Nonempty (algebraicClosure K Ω →+* Qb p) → IsFunctionFieldOfGenus (algebraicClosure K Ω) (CurvesBelowTowersStatements.GeometricFunctionField L) n → (∀ V, V ∈ S ↔ V.1.comap (CurvesBelowTowersStatements.geometricFunctionFieldInclusion L) ∈ C) → S.Nonempty →
  2 * n + S.card = r + 1 → ∃ (G : Type) (_ : Group G) (_ : TopologicalSpace G) (_ : IsTopologicalGroup G) (_ : T2Space G)
    (a : Fin r → G) (h : Ge L →* G), FeP P a ∧ Continuous h ∧ Function.Surjective h ∧ h.ker = NuS L C P
def FreeQuotientExamplesNumberField : Prop := ∀ (P : Set ℕ) (r : ℕ), 2 ≤ r → ∃ (K Ω Q : Type) (_ : Field K) (_ : NumberField K) (_ : Field Ω) (_ : Algebra K Ω) (_ : IsAlgClosed Ω)
  (L M : IntermediateField K Ω) (C : Set (ValuationSubring L)) (D : Set (ValuationSubring M)) (_ : Group Q) (_ : TopologicalSpace Q) (_ : IsTopologicalGroup Q)
  (_ : T2Space Q) (a : Fin r → Q) (h : Ge L →* Q) (i : Ge M →* Q), (∃ s : Finset K, Subfield.closure (s : Set K) = ⊤) ∧ Cv L C ∧ FeS P a ∧ Continuous h ∧
    Function.Surjective h ∧ NuS L C P ≤ h.ker ∧ (h.ker.map (Ge L).subtype).Normal ∧ M < L ∧ Cv M D ∧ i.ker = NuS M D P ∧
    ∀ (s : Ge L) (t : Ge M), (∀ x, t.1 x = s.1 x) → i t = h s
end ProPGrothendieck.ProSigmaFreeGroups
