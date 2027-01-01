import ArtinConjecture.SolubleLayers.LinearMethod.Families.Scalars.Sharpness
import ArtinConjecture.SolubleLayers.LinearMethod.Families.LimitFields.AlgebraicTwists
import ArtinConjecture.SolubleLayers.LinearMethod.BoundaryRingTheorems
import ArtinConjecture.SolubleLayers.LinearMethod.BoundaryVectors.UniversalSite
import ArtinConjecture.SolubleLayers.LinearMethod.LocalClassFieldTheory
noncomputable section
namespace ArtinSoluble.L.Fam
open IsLocalRing Filter Ultra Topology
open Z (Form IsFieldSeq IsSetSeq)
variable {p : ℕ} [Fact p.Prime] {B : Base p} [IsIso B] {W : Basic} {L L₁ : LimitField p}
  [B.Over L.toSubgroup] [B.Over L₁.toSubgroup] {S T : Set (Place p)} [Fact (IsLevel L.toSubgroup S)] {A A₁ : Type}
  [CommRing A] [IsLocalRing A] [IsNoetherianRing A] [PComplete p A] [IsAdicComplete (maximalIdeal A) A]
  [CommRing A₁] [IsLocalRing A₁] [IsNoetherianRing A₁] [PComplete p A₁] [IsAdicComplete (maximalIdeal A₁) A₁] {ν : Ch L}

theorem IsLift.isAlg {χ : Ch L} {χ' k} (h : IsLift B χ χ' k) (g : 𝔾 p) : Loc.IsAlg (B.comp g χ) ∧
    ∀ s : PadicAbsoluteGaloisGroup₂ p, Loc.integerWeights (B.comp g χ) (s.toAlgHom.comp (B.fld L g).val) = k (toAbsoluteGalois p (B.dec₀ s * g)) := Scal.isAlg h g

end ArtinSoluble.L.Fam
