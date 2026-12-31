import Functoriality.SmallRank.GaloisRepresentations.HarrisTrick.BaseChangeSupport
import Functoriality.SmallRank.GaloisRepresentations.AutomorphyLifting.SmoothPoints
open scoped Classical Pointwise
open CharactersWithLocalConditions AutomorphyLiftingStatement NumberField Filter Polynomial
open AutomorphicRepresentationsGL (Cusp Hecke CycExt incl)
open AutomorphicTensorProduct (Isob WBC IsWeakAutomorphicInduction isobaricSupport satI SphI und fd cf localComponentClass)
open BaseChangeAndInduction (cjI orb isobaricInfinitesimalCharacter)
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace AutomorphyLifting.BaseChangeDistinctCuspForms
open PolarisedDeformation PolarisedDeformation.hv
variable {c n e d : ℕ} {L M : Fld} [NumberField L] [NumberField M] {σ : Fin c → G}
  {l : ℕ} [Fact l.Prime] {θ : G → (Ol l)ˣ} {ι : Ql l ≃+* ℂ} {e' : ℕ} {w : Fin c → ℤ}
  {W : Rep c (Ol l)} {χ : Cusp M (Fin 1)} {B : Cusp L (Fin (n * c))} {ρ : Rep n (Ol l)}

lemma inf_C (S : da.Sp) (hnc : 0 < n * c) (w0 : W0 B) (h : L ≤ M) (t : FieldTower₃ L M) {C : Isob M} (uC : AutomorphicTensorProduct.Unit C)
    (bC : WBC h {cf B hnc} C) (τ : M →+* ℂ) : isobaricInfinitesimalCharacter C τ = apM (n * c) 1 := by
  rw [(da.spherical_and_infinitesimal_up_tower S t h _ _ (kb3.unitary_singleton_of_unitary hnc w0.1.1) uC bC).1 τ]
  simp only [isobaricInfinitesimalCharacter, Multiset.singleton_bind]
  exact hu.infinitesimalCharacter_of_weight_zero w0.2 _

end AutomorphyLifting.BaseChangeDistinctCuspForms
