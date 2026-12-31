import Functoriality.SmallRank.GaloisRepresentations.FontaineMazurPrimeRank.CyclotomicTower
import Functoriality.SmallRank.GaloisRepresentations.FontaineMazurRegularWeights.Hypotheses
import Functoriality.SmallRank.GaloisRepresentations.LiftingAnyWeight.Statement
import Functoriality.SmallRank.GaloisRepresentations.LiftingEveryRank.AttachedBaseChange

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp Hecke)

noncomputable section
namespace DworkFamily.X.PrimeSwitchCompositumData
open PolarisedDeformation DworkFamily DworkFamily.F DworkFamily.F.CyclotomicInductionSwitch DworkFamily.ClearedFamilyPolarisation DworkFamily.FiniteOrderTwist
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

lemma attachment_iff_of_odd {l n : ℕ} [Fact l.Prime] {K : Fld} [NumberField K] {π : Cusp K (Fin n)} {ι : Ql l ≃+* ℂ}
    {R : Rep n (Ol l)} (od : Odd n) : AutomorphyLifting.E.IsAttachedHalfExponent π ι (AutomorphyLifting.E.hf n) R ↔ PolarisedDeformation.IsAttachedIntegerExponent π ι (PolarisedDeformation.hf n) R := by
  have e : AutomorphyLifting.E.hf n = 2 * PolarisedDeformation.hf n := by
    obtain ⟨m, rfl⟩ := od
    simp only [AutomorphyLifting.E.hf, PolarisedDeformation.hf]
    omega
  rw [e]
  exact AutomorphyLifting.E.HalfExponentBaseChange.att_two_mul_iff π ι _ R

variable {N n u p l : ℕ} [Fact p.Prime] [Fact l.Prime] {jp : Qb →+* Ql p} {jl : Qb →+* Ql l}
  {ιp : Ql p ≃+* ℂ} {ιl : Ql l ≃+* ℂ} {Jp : Jac p jp} {Jl : Jac l jl}
  {Fp : Fam N n u p jp Jp} {Fl : Fam N n u l jl Jl} {C : ℕ} {L : Fld} [NumberField L] {c : Qb}
  {r : Rep n (Ol p)} {ψp : G → (Ol p)ˣ} {ψl : G → (Ol l)ˣ} {Lp : Fld} {τ : Qb}
  {η : G → (kl p)ˣ} {η' : G → (kl l)ˣ} {D₀ : Set (Ideal Zb)} {e m : ℕ} {c₁ τ₁ : Zb} {B : Finset ℕ} {μ : HodgeTateWeightFamily p}

end DworkFamily.X.PrimeSwitchCompositumData
