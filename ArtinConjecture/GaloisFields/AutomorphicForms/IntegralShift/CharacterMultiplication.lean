import ArtinConjecture.GaloisFields.Statements.GLnCohomology.TotallyComplex
import ArtinConjecture.GaloisFields.Statements.ZetaTower.OneLevel
set_option autoImplicit false
set_option maxHeartbeats 800000
open NumberField IsDedekindDomain CategoryTheory ArtinGalois.ZCoh
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.NormDetTwistShift
variable {L : NumberFieldOddRank} {V : Type} [AddCommGroup V] [Module ℂ V] {U : Subgroup (FiniteAdelicGL₁₂ L)}

structure CharacterTwist (U : Subgroup (FiniteAdelicGL₁₂ L)) (σ σ' : Representation ℂ (GL (Fin L.N) L.K) V) (c : FiniteAdelicGL₁₂ L →* ℂˣ) : Prop where
  one : ∀ u ∈ U, c u = 1
  eq : ∀ γ v, σ' γ v = (c (iK L γ) : ℂ) • σ γ v

variable {σ σ' : Representation ℂ (GL (Fin L.N) L.K) V} {c : FiniteAdelicGL₁₂ L →* ℂˣ}

theorem CharacterTwist.symm (T : CharacterTwist U σ σ' c) : CharacterTwist U σ' σ c⁻¹ :=
  ⟨fun u hu => by rw [MonoidHom.inv_apply, T.one u hu, inv_one],
   fun γ v => by rw [T.eq, smul_smul, MonoidHom.inv_apply, Units.inv_mul, one_smul]⟩

end ArtinGaloisProofs.NormDetTwistShift
