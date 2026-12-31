import Functoriality.SmallRank.GaloisRepresentations.AutomorphyLifting.Defs
import Functoriality.SmallRank.AutomorphicForms.UnitaryDefinitions.ConjugatePlace
import Functoriality.SmallRank.GaloisRepresentations.AttachedRepresentations.Existence

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)
open LocalHarmonicAnalysis.LinkedSegments (supp)

noncomputable section
namespace AutomorphyLifting.DescentStepTower
open PolarisedDeformation
set_option linter.unusedSectionVars false
variable {l n : ℕ} [Fact l.Prime] {K : Fld} [NumberField K]

def ovr (P : Ideal Zb) (hP : P.IsMaximal) : UnitarySimilitudeShimura.Over K (pt K P hP).v := ⟨P, hP, rfl⟩

theorem fr_tr {r R : Rep n (Ol l)} {ι : Ql l ≃+* ℂ} {P : Ideal Zb} {H : ℂ[X]} (rR : IsRep (Gal K) R)
    {X : GL (Fin n) (Ql l)} (hX : ∀ g ∈ Gal K, gen R g = X * gen r g * X⁻¹) (h : UnitarySimilitudeShimura.HasFrobeniusCharpoly ι K P r H) :
    UnitarySimilitudeShimura.HasFrobeniusCharpoly ι K P R H := by
  refine ⟨fun g hg => gen_inj ?_, fun φ hφ => ?_⟩
  · have e : gen r g = 1 := by simp only [gen, h.1 g hg, map_one]
    have e2 : gen R g = 1 := by rw [hX g hg.2, e, mul_one, mul_inv_cancel]
    simpa only [gen, map_one] using e2
  · rw [hX _ (inv_mem hφ.1), Units.val_mul, Units.val_mul, Matrix.coe_units_inv, Matrix.charpoly_units_conj]
    exact h.2 φ hφ

end AutomorphyLifting.DescentStepTower
