import ArtinConjecture.SolubleLayers.BoundaryPoints.Hypotheses
import ArtinConjecture.SolubleLayers.BoundaryPoints.LayersAndTori
import ArtinConjecture.SolubleLayers.BoundaryPoints.Enlargement
import ArtinConjecture.SolubleLayers.BoundaryPoints.Local.LocalGroups
import ArtinConjecture.SolubleLayers.BoundaryPoints.BoundaryRing.Twisting
import ArtinConjecture.SolubleLayers.BoundaryPoints.BoundaryRing.AutomaticContinuity
import ArtinConjecture.SolubleLayers.Algebra.Determinants.Amitsur
import ArtinConjecture.SolubleLayers.PadicPeriods.Weights
import ArtinConjecture.SolubleLayers.PadicPeriods.StationaryPhase.BanachRingSums

noncomputable section
namespace ArtinSoluble.D
open Filter Topology IsLocalRing BoundaryPointRing
open PadicHodge (Qp)
variable {p : ℕ} [Fact p.Prime] {D : Fields p} {Y : Data D} {L : D.TotallyRealLayer}
  {C : Type} [NormedField C] [NormedAlgebra (Qp p) C] {Z : Zeta Y C} {𝒯 : Torus Y L} {η : L.G →* (Qp p)ˣ}

namespace BoundaryPointRing

instance : IsInt p Y.O := ⟨Y.O_injective, Y.O_range⟩

instance : Nonempty (Y.𝕋 →ₐ[Y.O] Y.O) := ⟨Y.origin, fun a => by simp [ArtinSoluble.R.Family.origin, Y.axis_O]⟩

instance isPrime_𝔓 : Y.𝔓.IsPrime := RingHom.ker_isPrime _

instance : NeZero D.f := ⟨by have := D.three_le; omega⟩

instance : CharP (Y.𝕋 ⧸ Y.𝔓) p := (CharP.charP_iff_prime_eq_zero Fact.out).2 (by
  rw [← map_natCast (Ideal.Quotient.mk _), Ideal.Quotient.eq_zero_iff_mem, ArtinSoluble.R.Family.𝔓, RingHom.mem_ker, map_natCast,
    ← map_natCast (algebraMap (ResidueField Y.O) _), CharP.cast_eq_zero, map_zero])

end BoundaryPointRing

end ArtinSoluble.D
