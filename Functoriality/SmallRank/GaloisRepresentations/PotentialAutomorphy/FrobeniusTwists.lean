import Functoriality.SmallRank.GaloisRepresentations.PotentialAutomorphy.DicksonUnipotent
import Functoriality.SmallRank.GaloisRepresentations.FontaineMazurGL2.PrimeFieldRepresentation
import Functoriality.SmallRank.EllipticCurves.TotallyRealModularity.GoodModels
import Functoriality.SmallRank.GaloisRepresentations.LiftingEveryRank.FrobeniusData
import Functoriality.SmallRank.EllipticCurves.TotallyRealModularity.SmoothingAverages
import Functoriality.SmallRank.GaloisRepresentations.AttachedRepresentations.DeRhamCharacters
import Functoriality.SmallRank.LFunctions.RankinSelbergData.NonvanishingRightOfHalf
import Functoriality.SmallRank.GaloisRepresentations.ConjugateSelfDual.FromSplitPrimes
import Functoriality.SmallRank.GaloisRepresentations.FontaineMazurCompatibleSystems.CharacterExistence
import Functoriality.SmallRank.EllipticCurves.TotallyRealModularity.ChebotarevDegreeOne
import Functoriality.SmallRank.EllipticCurves.TotallyRealModularity.PairingOfInductions
import Functoriality.SmallRank.AutomorphicForms.DworkAutomorphy.PolarisationOfTwists
import Functoriality.SmallRank.GaloisRepresentations.FontaineMazurPrimeRank.CyclotomicTower
section
open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial Filter
open AutomorphicRepresentationsGL (Cusp Hecke)
open AutomorphicTensorProduct (Isob cf WBC twI satI)
noncomputable section
namespace TotallyRealModularity.D.s

open PolarisedDeformation (pt Sph UnramifiedWithFrobeniusCharpoly IsUnitaryConjSelfDual)
variable {l : ℕ} [Fact l.Prime]

theorem realSubfield_sup_imaginaryQuadratic {K E₀ : Fld} (tK : TR K) (iq : ImaginaryQuadratic E₀) : PolarisedDeformation.kp (K ⊔ E₀) = K ∧ (∀ c, PolarisedDeformation.GreenbergWilesCohomology.Conj c → c ∉ Gal (K ⊔ E₀)) ∧
    ∀ g ∈ Gal K, ∀ x ∈ Gal (K ⊔ E₀), g * x * g⁻¹ ∈ Gal (K ⊔ E₀) := by
  obtain ⟨d, δ, d0, hδ, e⟩ := id iq
  have δ0 : δ ≠ 0 := fun z => by
    rw [z] at hδ
    have : (d : Qb) = 0 := by simpa using hδ.symm
    exact d0.ne' (by exact_mod_cast this)
  have cx : ∀ c, PolarisedDeformation.GreenbergWilesCohomology.Conj c → c ∉ Gal (K ⊔ E₀) := fun c hc z => by
    have a := (mem_Gal_sup.1 z).2
    rw [e, mem_Gal_adjoin, PolarisedDeformation.mh1.conj_neg d0 hδ hc] at a
    exact δ0 (self_eq_neg.1 a.symm)
  refine ⟨le_antisymm (fun x hx => mem_of_fixed fun g hg => ?_) (PolarisedDeformation.hf.totallyReal_le_maximalRealSubfield tK le_sup_left), cx,
    fun g hg h hh => mem_Gal_sup.2 ⟨mul_mem (mul_mem hg (mem_Gal_sup.1 hh).1) (inv_mem hg), by
      simpa using iq.conj g⁻¹ (mem_Gal_sup.1 hh).2⟩⟩
  obtain ⟨hxL, hxc⟩ := PolarisedDeformation.hf.mem_maximalRealSubfield_iff₂.1 hx
  by_cases hgL : g ∈ Gal (K ⊔ E₀)
  · exact mem_Gal.1 hgL x hxL
  obtain ⟨c, hc⟩ := PolarisedDeformation.ka.exists_conj
  have cK := EllipticTateModule.SolubleExtensionBadPlaces.conj_K tK hc
  have two : g * c ∈ Gal E₀ := by
    rw [e]
    exact EllipticTateModule.SolubleExtensionBadPlaces.gal_two hδ (fun w => hgL (mem_Gal_sup.2 ⟨hg, e ▸ w⟩)) fun w => cx c hc (mem_Gal_sup.2 ⟨cK, e ▸ w⟩)
  have w := mem_Gal.1 (mem_Gal_sup.2 ⟨mul_mem hg cK, two⟩ : g * c ∈ Gal (K ⊔ E₀)) x hxL
  rwa [AlgEquiv.mul_apply, hxc c hc] at w

end TotallyRealModularity.D.s
end
end
