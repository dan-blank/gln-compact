import Functoriality.SmallRank.GaloisRepresentations.FontaineMazurRegularWeights.Hypotheses
import Functoriality.SmallRank.GaloisRepresentations.FontaineMazurPrimeRank.ChoiceOfFields
import Functoriality.SmallRank.GaloisRepresentations.FontaineMazurPrimeRank.CyclotomicSubgroups
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial

noncomputable section
namespace DworkFamily.X.RegularWeightInitialReduction
open PolarisedDeformation DworkFamily DworkFamily.InitialDataFieldChoice DworkFamily.GaloisDataAscent DworkFamily.ClearedFamilyPolarisation DworkFamily.F DworkFamily.F.ChoiceOfFields
set_option backward.isDefEq.respectTransparency false

variable {e n u p l : ℕ} [Fact p.Prime] [Fact l.Prime] {jp : Qb →+* Ql p} {jl : Qb →+* Ql l}
  {ιp : Ql p ≃+* ℂ} {ιl : Ql l ≃+* ℂ} {Jp : Jac p jp} {Jl : Jac l jl}
  {Fp : Fam e n u p jp Jp} {Fl : Fam e n u l jl Jl} {L₀ L : Fld} {c : Qb}
  {ψp : G → (Ol p)ˣ} {ψl : G → (Ol l)ˣ} {D₀ : Set (Ideal Zb)}

lemma cyc_nrm (N : ℕ) : (Gal (cyc N)).Normal := ⟨fun h hh g => Fr.gal_cyc_of fun z hz => by
  have w : (g⁻¹ z) ^ N = 1 := by rw [← map_pow, hz, map_one]
  have q := Fr.gal_cyc_root hh w
  show g (h (g⁻¹ z)) = z
  rw [q]
  exact g.apply_symm_apply z⟩

lemma gal_cyc (N : ℕ) : GalOver ⊥ (cyc N) := ⟨bot_le, fun g _ h hh => (cyc_nrm N).conj_mem h hh g⟩

end DworkFamily.X.RegularWeightInitialReduction

end
end
