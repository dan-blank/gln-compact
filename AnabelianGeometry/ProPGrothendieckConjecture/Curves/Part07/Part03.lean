import AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part07.Part02
import AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part03.Part07
import AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part03.Part10
import AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.Rigidity.CharacterStabilizer

noncomputable section
namespace ProPGrothendieck.CurveTowers.M
open Filter Topology IntermediateField ProPGrothendieck.SurfaceActionWeightCriterion ProPGrothendieck.SurfaceActionLimitTower.C Module
open AbsoluteGrothendieck.L0 (Qb)
variable {p : ℕ} [Fact p.Prime] {K κ Ω E : Type} [Field K] [Field κ] [Algebra K κ] [Field Ω] [Algebra (Qb p) Ω] [Group E] {Y : ClosedProPSurfaceGroup p}
def ciF (L Ω : Type) [Field L] [Field Ω] [Algebra L Ω] : (Ω ≃ₐ[L] Ω) →* RingAut Ω := .mk' AlgEquiv.toRingEquiv fun _ _ => rfl
variable [IsAlgClosed Ω] {B : Finset Ω} {h : Ge (adjoin (Qb p) (B : Set Ω)) →* Y.Q} (gh : HyperbolicCurves.IsProPCurveGroup p ∅ h)
include gh
variable [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E] [IsAlgClosure K κ] {ι : κ →+* Qb p} {j : Y.Q →* E} {π : E →* (κ ≃ₐ[K] κ)}
  (jc : Continuous j) (ji : Function.Injective j) (pc : Continuous π) (pk : π.ker = j.range)
include jc ji pc pk
omit jc ji pc pk
end ProPGrothendieck.CurveTowers.M
