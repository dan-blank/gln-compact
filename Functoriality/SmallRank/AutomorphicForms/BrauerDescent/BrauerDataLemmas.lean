import Functoriality.SmallRank.GaloisRepresentations.FontaineMazurPrimeRank.GaloisStepData
import Functoriality.SmallRank.AutomorphicForms.BrauerDescent.AttachedRepresentationMatching
import Functoriality.SmallRank.AutomorphicForms.CMBaseChange.ArtinRepresentations
import Functoriality.SmallRank.AutomorphicForms.Definitions.HypothesisBundles
import Functoriality.SmallRank.Parts.Part01
section

open NumberField Filter
open scoped Classical Pointwise
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace DworkFamily.F.PrimeRankBrauerDescent
open AutomorphicRepresentationsGL hiding WBC
open PolarisedDeformation WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicTensorProduct BaseChangeAndInduction SolubleTowers
open DworkFamily.BrauerGaloisStep

variable {l n : ℕ} [Fact l.Prime] {L Lp : Fld} [NumberField L] {ι : Ql l ≃+* ℂ} {r : Rep n (Ol l)}

namespace PrimeRankBrauerData
variable (b : PrimeRankBrauerData l n L Lp ι r)

def Φ (i : b.I) : G → ℂ := th ι (hf n) r * subgroupExtendByZero₃ fun g : Gal (b.E i) => ((b.c i g : ℂˣ) : ℂ)
def Ψ (i : b.I) : G → ℂ := induceCharacter (Gal L) (Gal (b.E i)) (restrictConjCharacter (Gal (b.E i)) 1 (b.Φ i))

end PrimeRankBrauerData
end DworkFamily.F.PrimeRankBrauerDescent
end
end
section

open NumberField Filter
open scoped Classical Pointwise
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace DworkFamily.BrauerGaloisStep
open AutomorphicRepresentationsGL hiding WBC
open PolarisedDeformation WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicTensorProduct BaseChangeAndInduction SolubleTowers

variable {l n : ℕ} [Fact l.Prime] {L Lp : Fld} [NumberField L] [NumberField (Lp ⊔ L : Fld)] {ι : Ql l ≃+* ℂ}
  {r : Rep n (Ol l)} {D : Set (Ideal Zb)} {π' : Cusp (Lp ⊔ L : Fld) (Fin n)}

lemma conj_mem {K : Fld} {c : G} (hc : GreenbergWilesCohomology.Conj c) : c ∈ Gal (kp K) :=
  mem_Gal.2 fun x hx => (IntermediateField.mem_fixedField_iff _ _).1 (IntermediateField.mem_inf.1 hx).2 c
    (Subgroup.subset_closure hc)

lemma cc_eq {k : Fld} [NumberField k] [IsCMField k] {c : G} (h : GreenbergWilesCohomology.Conj c) (a : k) :
    (IsCMField.complexConj k a : Qb) = c a := by
  obtain ⟨φ, h⟩ := h
  exact φ.injective (by
    rw [h]; exact IsCMField.complexEmbedding_complexConj _ (φ.comp (algebraMap _ Qb)) a)

lemma ex_conj : ∃ c : G, GreenbergWilesCohomology.Conj c := by
  let φ : Qb →+* ℂ := (IsAlgClosed.lift (R := ℚ) (M := ℂ) (S := Qb)).toRingHom
  obtain ⟨c, hc⟩ := CharactersWithLocalConditions.exists_conj φ
  exact ⟨c, φ, hc⟩

end DworkFamily.BrauerGaloisStep
end
end
