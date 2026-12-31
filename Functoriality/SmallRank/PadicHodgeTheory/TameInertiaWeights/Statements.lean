import Functoriality.SmallRank.GroupTheory.LarsenPink.TypeAStatement
import Functoriality.SmallRank.PadicHodgeTheory.AdmissibleRepresentations.TransportToPlaces
import Functoriality.SmallRank.PadicHodgeTheory.PotentialDiagonalisability.BreuilKisinCrystallineLattices

open scoped Matrix
open CharactersWithLocalConditions AutomorphyLiftingStatement PadicHodge

namespace LarsenPink

noncomputable def integersToResidueClosure {p : ℕ} [Fact p.Prime] (E : PadicCoeffField p) : OE E →+* kl p :=
  (IsLocalRing.residue (Ol p)).comp ((OE E).val.toRingHom.codRestrict (Ol p) fun a => by
    have := a.2.2
    rw [Valuation.mem_valuationSubring_iff]
    exact_mod_cast this)

end LarsenPink
