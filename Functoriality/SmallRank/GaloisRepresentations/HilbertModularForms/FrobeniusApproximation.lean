import Functoriality.SmallRank.GaloisRepresentations.HilbertBaseChange.UltrametricIntegers
import Functoriality.SmallRank.GaloisRepresentations.ConjugateSelfDual.FromSplitPrimes
import Functoriality.SmallRank.GaloisRepresentations.UnitaryGroups.Places
import Functoriality.SmallRank.ClassFieldTheory.ArtinMap.ReciprocityStatements
import Functoriality.SmallRank.ClassFieldTheory.Reciprocity.Chebotarev
import Functoriality.SmallRank.RealGroups.LanglandsClassification.Main
import Functoriality.SmallRank.AutomorphicForms.FlathNumberField.Main
open scoped NumberField Classical Topology
open NumberField IsDedekindDomain Polynomial Filter
open CharactersWithLocalConditions AutomorphyLiftingStatement
open AutomorphicRepresentationsGL (Cusp)
noncomputable section
namespace HilbertGaloisRepresentation
lemma cheb_near {F : Fld} [NumberField F] (N₀ : Fld) [FiniteDimensional ℚ N₀] (hF : F ≤ N₀) {g : G}
    (hg : g ∈ Gal F) {t : Set G} (ht : t ∈ 𝓝 g) (B : Finset ℕ) (hB : ∀ p ∈ B, p.Prime) :
    ∃ (P : Ideal Zb) (_ : P.IsMaximal) (M : Fld), (∀ p ∈ B, (p : Zb) ∉ P) ∧ N₀ ≤ M ∧ Ine P ⊓ Gal F ≤ Gal M ∧
      ∃ φ ∈ t, IsFrob F P φ ∧ g⁻¹ * φ ∈ Gal M := by
  have c : ContinuousAt (fun x : G => g * x) 1 := by fun_prop
  have := c.tendsto (by rwa [mul_one])
  obtain ⟨Nn, hN, hs⟩ := (krullTopology_mem_nhds_one_iff ℚ Qb _).1 this
  have := hN
  obtain ⟨M, fdM, hkM, hM⟩ := CharactersWithLocalConditions.exists_normal (N₀ ⊔ Nn)
  obtain ⟨P, hP, hB', hI, φ, hφ, hφg⟩ := (WeilDeligneTheory.chebotarev ClassFieldsTheory.chebotarev_holds₂) F M fdM
    ⟨hF.trans (le_sup_left.trans hkM), fun x _ h hh => hM x h hh⟩ g hg B hB
  have e : g⁻¹ * φ ∈ Gal M := by simpa using inv_mem hφg
  refine ⟨P, hP, M, hB', le_sup_left.trans hkM, hI, φ, ?_, hφ, e⟩
  have h3 := hs (Gal_anti (le_sup_right.trans hkM) e)
  simpa using h3
end HilbertGaloisRepresentation
