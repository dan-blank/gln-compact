import ArtinConjecture.SolubleLayers.CharacterMainConjecture.HolomorphicIdentity.Defs
import ArtinConjecture.SolubleLayers.CharacterMainConjecture.CriticalTwists.AlgebraicSequences
import ArtinConjecture.SolubleLayers.CharacterMainConjecture.HolomorphicIdentity.BoundedHolomorphicRing
import ArtinConjecture.SolubleLayers.LinearMethod.Families.Hypotheses.CuspForms
noncomputable section
namespace ArtinSoluble.C.Mix.HolomorphicIdentity
open Filter Lines
open PadicHodge (Qp Γ epsL)
open scoped SpreadingBranches

variable {p : ℕ} [Fact p.Prime] {B : Z.Base p} {t : Typ B} {K L : LimitField p} {S T : Set (Place p)} {F : Z.Flip B} {τ : GQ}
  {χ η : Z.Twist L} {l l' : GQ → ℤ}

theorem IsAlgPt.mul (fixed : IsFixedField L.toSubgroup) (hT : IsLevel L T) (h : IsAlgPt B T χ l) (h' : IsAlgPt B T η l') :
    IsAlgPt B T (χ * η) (l + l') := let ⟨_, _, h⟩ := h; let ⟨_, _, k⟩ := h'; ⟨_, _, AlgebraicSequences₂.mul h k⟩

end ArtinSoluble.C.Mix.HolomorphicIdentity
