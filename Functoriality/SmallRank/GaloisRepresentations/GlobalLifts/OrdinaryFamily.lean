import Functoriality.SmallRank.GaloisRepresentations.SerreFontaineMazur.Defs
import Functoriality.SmallRank.GaloisRepresentations.Patching.PowerSeriesQuotients
import Functoriality.SmallRank.AutomorphicForms.DworkAutomorphy.CharactersOverTowers
import Functoriality.SmallRank.GaloisRepresentations.AttachedRepresentations.CrystallineTensorProducts
import Functoriality.SmallRank.GaloisRepresentations.LocalLiftingRings.TameRelation
section
open scoped Matrix Pointwise Classical TensorProduct
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing LocalLiftingRing.A IsLocalRing NumberField
open PolarisedDeformation (integralCyclotomicChar V van IsGeometricallyIrreducibleSet quotientKrullDim Pt)
noncomputable section
namespace TotallyRealModularity.OrdinaryLocalFamily
variable {l : ℕ} [Fact l.Prime] {E : Cf l} {F : Fld} {P : Ideal Zb}

theorem cris_c1 (fd : FiniteDimensional ℚ F) (hP : P.IsMaximal) (hl : (l : Zb) ∈ P) {ψ : G → (Ol l)ˣ}
    (r : IsRep (loc F P) (PolarisedDeformation.c1 ψ)) (u : ∀ g ∈ Ine P ⊓ Gal F, ψ g = 1) :
    PadicHodge.D.cris 1 l F P (PolarisedDeformation.c1 ψ) ∧ PadicHodge.D.dR 1 l F P (PolarisedDeformation.c1 ψ) fun _ => {0} := by
  have hL := PadicHodge.local_admissibility_laws l
  have hT := PadicHodge.trans l
  have key : ∀ j, PadicHodge.Ind j P → PadicHodge.Crys (PadicHodge.localGaloisComap j F P) (PadicHodge.localPullbackRep j (PolarisedDeformation.c1 ψ)) ∧
      ∀ γ, PadicHodge.HasHT (PadicHodge.localGaloisComap j F P) (PadicHodge.localPullbackRep j (PolarisedDeformation.c1 ψ)) γ (Multiset.replicate 1 0) := fun j hj =>
    hL.unr 1 _ _ ((hT.rep 1 P j F _ hj fd).1 r) fun g hg d => by
      have m : PadicHodge.res j g ∈ Ine P ⊓ Gal F := ⟨(hT.ine P j g hj).2 d, (Subgroup.mem_inf.1 hg).2⟩
      show gen (PolarisedDeformation.c1 ψ) (PadicHodge.res j g) = 1
      have : PolarisedDeformation.c1 ψ (PadicHodge.res j g) = 1 := Units.ext (by
        rw [TensorProductLifting.diagonalCharacters_val₂, u _ m]; simp)
      rw [gen, this, map_one]
  exact ⟨⟨⟨fd, hP, hl, r⟩, fun j hj => (key j hj).1⟩, ⟨⟨fd, hP, hl, r⟩, fun j hj =>
    ⟨hL.cris_dR _ _ _ (key j hj).1, by simpa using (key j hj).2 1⟩⟩⟩

end TotallyRealModularity.OrdinaryLocalFamily
end
end
