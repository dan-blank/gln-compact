import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupStatement
import AnabelianGeometry.ProPGrothendieckConjecture.CurveGroupHomomorphisms

noncomputable section
namespace ProPGrothendieck.ProSigmaSurfaceGroups
open AbsoluteGrothendieck AbsoluteGrothendieck.SecondMomentDistributions IntermediateField
open AbsoluteGrothendieck.L0 (Qb)
open AbsoluteGrothendieck.NodalSurfaceGroup (ActsOnSecondHomologyBy)
variable (p : ℕ) [Fact p.Prime] (P : Set ℕ) (k Q F : Type) [Field k] [CharZero k] [IsAlgClosed k]
  [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q] [T2Space Q] [TotallyDisconnectedSpace Q]
  [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F] {g : ℕ}
variable {Q} in
def IsOddProSigmaSurfaceGroup (a b : Fin g → Q) : Prop := p ≠ 2 ∧ p ∈ P ∧ SfS P a b ∧ ∀ U : OpenNormalSubgroup Q, ∀ q, q.Prime → q ∣ U.toSubgroup.index → q ∈ P
variable (a b : Fin g → Q)
def SurfaceLevelProPQuotients : Prop := IsOddProSigmaSurfaceGroup p P a b → ∀ (V : Subgroup Q) (q : V →* F), IsOpen (V : Set Q) → V.Normal → ProfiniteSurfaceGroupLocal.Up p V q →
  (∀ s : Q, (∀ u u' : V, (u' : Q) = s * u * s⁻¹ → q u' = q u) → s ∈ V) ∧ ∃ α β : Fin (V.index * (g - 1) + 1) → (⊤ : Subgroup F), IsOddProPSurfaceGroup p α β ∧
    ∀ (ψ : MulAut Q) (κ : MulAut F) u, Continuous ψ → (∀ v : V, ∃ v' : V, (v' : Q) = ψ v ∧ q v' = κ (q v)) → (ActsOnSecondHomologyBy p (tp a) (tp b) ψ u ↔ ActsOnSecondHomologyBy p α β κ u)
variable (K : Type) [Field K] [Algebra K k] [Algebra.IsAlgebraic K k]
def B1 : Prop := ForallProSigmaSurfaceQuotients fun p _ P K Ω Q _ _ _ L _ _ g a b h => CompactSpace Q ∧ TotallyDisconnectedSpace Q ∧ IsOddProSigmaSurfaceGroup p P a b ∧
  ∀ [CharZero (algebraicClosure K Ω)] [IsAlgClosed (algebraicClosure K Ω)], (∃ T e, Rep L h T e) ∧
    (Nonempty (algebraicClosure K Ω →+* Qb p) → ∀ T e, Rep L h T e → (T.IsFreeOnPlacesWithGenus g ↔ h.ker = NuS L ∅ P))
def InertiaFixedRootHasValueBelow : Prop := ∀ (F Ω : Type) [Field F] [Field Ω] [Algebra F Ω] [IsGalois F Ω] (V : ValuationSubring Ω) (r : Ω) (n : ℕ),
  (∀ m : ℕ, m ≠ 0 → V.valuation m = 1) → n ≠ 0 → r ^ n ∈ Set.range (algebraMap F Ω) →
  (∀ s : Ω ≃ₐ[F] Ω, (∀ x ∈ V, V.valuation (s x - x) < 1) → s r = r) → ∃ y, V.valuation r = V.valuation (algebraMap F Ω y)
end ProPGrothendieck.ProSigmaSurfaceGroups
