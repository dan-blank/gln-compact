import Functoriality.SmallRank.AutomorphicForms.InductionCuspidality.BaseChangeDecomposition
import Functoriality.SmallRank.GaloisRepresentations.AutomorphyLifting.SmoothPoints
import Functoriality.SmallRank.GaloisRepresentations.AttachedRepresentations.Main
open scoped Classical Pointwise
open CharactersWithLocalConditions AutomorphyLiftingStatement NumberField Filter Polynomial
open AutomorphicRepresentationsGL (Cusp Hecke CycExt incl)
open AutomorphicTensorProduct (Isob WBC IsWeakAutomorphicInduction isobaricSupport satI SphI und fd cf localComponentClass)
open BaseChangeAndInduction (cjI orb isobaricInfinitesimalCharacter)
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace AutomorphyLifting.OddAbelianUninduction
open PolarisedDeformation PolarisedDeformation.hv AutomorphyLifting.BaseChangeDistinctCuspForms
variable {c n e : ℕ} {L M : Fld} [NumberField L] [NumberField M] {σ : Fin c → G}
  {l : ℕ} [Fact l.Prime] {θ : G → (Ol l)ˣ} {ι : Ql l ≃+* ℂ} {e' : ℕ} {w : Fin c → ℤ}
  {W : Rep c (Ol l)} {χ : Cusp M (Fin 1)} {B : Cusp L (Fin (n * c))} {ρ : Rep n (Ol l)}

lemma ap_nodup (N : ℕ) : (apM N 1).Nodup := by
  refine Multiset.Nodup.map (fun i j h => ?_) (Multiset.nodup_range N)
  simpa using h

end AutomorphyLifting.OddAbelianUninduction
