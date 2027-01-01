import ArtinConjecture.SolubleLayers.BoundaryPoints.Local.LocalGroups
import ArtinConjecture.SolubleLayers.BoundaryPoints.Torus
import ArtinConjecture.SolubleLayers.FittingIdeals.BasicData
import ArtinConjecture.SolubleLayers.PadicPeriods.SenTheorem
import ArtinConjecture.SolubleLayers.ZetaCocycles.FlippedFunctions
import ArtinConjecture.SolubleLayers.FittingIdeals.BasicData.UniversalTwists
import ArtinConjecture.SolubleLayers.Algebra.CompleteLocalRings.CompletedLocalRing
import ArtinConjecture.SolubleLayers.BoundaryPoints.Local.LocalGroups
import ArtinConjecture.SolubleLayers.BoundaryPoints.Hypotheses
import ArtinConjecture.SolubleLayers.BoundaryPoints.Tame
import ArtinConjecture.SolubleLayers.PadicPeriods.BoundaryExistence
import ArtinConjecture.SolubleLayers.FittingIdeals.SliceData.MeasureHypotheses
import ArtinConjecture.SolubleLayers.TwistPolynomials.FieldOfValues
import ArtinConjecture.SolubleLayers.TwistPolynomials.Characters.OneUnits

noncomputable section

namespace ArtinSoluble.Z

open Filter Topology ArtinSoluble.D
open PadicHodge (Qp)

variable {p : ℕ} [Fact p.Prime] {B : Base p} {F : Flip B} {D : Fields p} {Y : Data D} {L L' : D.TotallyRealLayer} {S T : Set (Place p)}

namespace ZetaCocycleBoundary

variable (𝒯 : Torus Y L) (ξ : P.Chars p (Fin 𝒯.k)) {η : L.G →* (Qp p)ˣ}

def ell (l : L.G → ℤ_[p]) : L.G →ₜ* Multiplicative ℚ_[p] := Classical.epsilon fun f => ∀ g, (f g).toAdd = l g

end ZetaCocycleBoundary

namespace Flip

variable (F)

theorem v_eq : F.v = B.inducedPlace F.τ₀ := by simpa [B.placesOf_eq] using F.v_mem

theorem exists_fr : ∃ s, F.v.IsFrob (B.loc F.τ₀ s)⁻¹ := by
  obtain ⟨φ, h⟩ := F.v.exists_isFrob
  exact ((B.mem_D_inducedPlace F.τ₀).1 (F.v_eq ▸ inv_mem h.mem_D)).imp fun s e => by rwa [e, inv_inv]

def fr : PadicHodge.Γ p := F.exists_fr.choose

def tau (n : ℕ) : GQ := F.τ₀ * B.loc F.τ₀ (F.fr ^ n)

variable (D) in
structure Fits : Prop where
  E : ∀ g, g ∈ D.E.E ↔ toAbsoluteGalois p g ∈ B.E
  k : ∀ g, g ∈ D.𝔨 ↔ toAbsoluteGalois p g ∈ F.k
  loc : ∃ a ∈ F.k, D.w = B.place (F.τ₀ * a) ∧ D.loc = B.dec (F.τ₀ * a)

end Flip

end ArtinSoluble.Z
