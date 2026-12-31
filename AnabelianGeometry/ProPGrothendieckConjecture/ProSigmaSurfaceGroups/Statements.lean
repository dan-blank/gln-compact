import AnabelianGeometry.ProPGrothendieckConjecture.ProSigmaSurfaceGroups
import AnabelianGeometry.ProPGrothendieckConjecture.CurveGroupHomomorphisms.Defs

noncomputable section
namespace ProPGrothendieck.ProSigmaSurfaceGroups
open AbsoluteGrothendieck AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.SecondMomentDistributions IntermediateField
open AbsoluteGrothendieck.L0 (Qb)
def aLV : Prop := ∀ (p : ℕ) [Fact p.Prime] (P : Set ℕ)
    (Q : Type) [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q] [T2Space Q] [TotallyDisconnectedSpace Q]
    (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F]
    {g : ℕ} (a b : Fin g → Q), SurfaceLevelProPQuotients p P Q F a b
def ProSigmaQuotientTowers : Prop := ACv fun K Ω _ _ _ _ _ L C => ∀ (P : Set ℕ) (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
  (h : Ge L →* G), Continuous h → Function.Surjective h → NuS L C P ≤ h.ker → (CompactSpace G ∧ TotallyDisconnectedSpace G ∧
    ∀ U : OpenNormalSubgroup G, ∀ q, q.Prime → q ∣ U.toSubgroup.index → q ∈ P) ∧
  (∃ T e, Rep L h T e) ∧ ∀ T e, Rep L h T e → (fx (algebraicClosure K Ω) T.af ⊤).map e = CurvesBelowTowersStatements.GeometricFunctionField L ∧
    ((∀ (O : Place (algebraicClosure K Ω) T.KK) (d : G), ProfiniteSurfaceGroupLocal.MapsPlaceTo T.af d O O → d = 1) ↔ NuS L ∅ P ≤ h.ker)
def CompleteCurveProPGroup : Prop := ACv fun K Ω _ _ _ _ _ L _ => ∀ (p : ℕ) [Fact p.Prime] (P : Set ℕ) (g : ℕ), Nonempty (algebraicClosure K Ω →+* Qb p) →
  IsFunctionFieldOfGenus (algebraicClosure K Ω) (CurvesBelowTowersStatements.GeometricFunctionField L) g → 2 ≤ g → ∃ (G : Type) (_ : Group G) (_ : TopologicalSpace G) (_ : IsTopologicalGroup G) (_ : T2Space G)
    (a b : Fin g → G) (h : Ge L →* G), SfS P a b ∧ Continuous h ∧ Function.Surjective h ∧ h.ker = NuS L ∅ P
end ProPGrothendieck.ProSigmaSurfaceGroups
