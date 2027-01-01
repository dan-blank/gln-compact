import ArtinConjecture.SolubleLayers.BoundaryPoints.Hypotheses
import ArtinConjecture.SolubleLayers.SelmerGroups.Kurihara.EulerFactors
import ArtinConjecture.SolubleLayers.SelmerGroups.AuxiliaryPrimes
import ArtinConjecture.SolubleLayers.SelmerGroups.Representations.Basic
import ArtinConjecture.SolubleLayers.FittingIdeals.BasicData
import ArtinConjecture.SolubleLayers.PadicPeriods.Continuity
import ArtinConjecture.SolubleLayers.Algebra.CompleteLocalRings.Completeness
import ArtinConjecture.SolubleLayers.BoundaryPoints.Local.LocalGroups
import ArtinConjecture.SolubleLayers.PadicPeriods.SenTheorem
import ArtinConjecture.SolubleLayers.BoundaryPoints.BoundaryRing.Twisting
import ArtinConjecture.SolubleLayers.BoundaryPoints.BoundaryRing.AutomaticContinuity
import ArtinConjecture.SolubleLayers.Algebra.Determinants.Amitsur
import ArtinConjecture.SolubleLayers.PadicPeriods.StationaryPhase.BanachRingSums
noncomputable section
namespace ArtinSoluble.D
open Lines Matrix Filter
open PadicHodge (Qp)
variable {p : ℕ} [Fact p.Prime] {J B B' W : Finset (Marked p)} {q : Marked p}
  {C : Type} [NormedField C] [NormedAlgebra (Qp p) C] 
  {R A : Type} [CommRing R] [CommRing A] {w : Place p}
open Polynomial hiding C

theorem isFrob_frob (K : LimitField p) (w : Place p) : w.IsFrob K (frob K w) :=
  (w.exists_isFrob K).elim fun φ h => Classical.epsilon_spec (p := fun φ : K.toSubgroup => w.IsFrob K φ.1) ⟨⟨φ, h.1⟩, h⟩

end ArtinSoluble.D
