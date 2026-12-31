import ArtinConjecture.AllFieldsProofs.HeckeAlgebras.SchwartzHomology.AnnihilationStatement
import Mathlib.RepresentationTheory.Homological.GroupHomology.Functoriality
import Mathlib.RepresentationTheory.Homological.GroupCohomology.Basic
import Mathlib.Algebra.Module.PID
import Mathlib.Algebra.Module.Injective

set_option autoImplicit false
set_option maxHeartbeats 800000
open CategoryTheory
noncomputable section
namespace ArtinAllFieldsLemmas.CongruenceUnimodularity

variable {Γ O Tc : Type} [Group Γ] [CommRing O] [IsDomain O] [IsPrincipalIdealRing O] [CommRing Tc]
  (ι : O →+* ℂ) {A : Rep.{0} O Γ} {C : Rep.{0} Tc Γ}

def evC (P : C → (A →ₛₗ[ι] ℂ)) {n : ℕ} (φ : (Fin n → Γ) → C) : ((Fin n → Γ) →₀ A) →+ ℂ :=
  Finsupp.liftAddHom fun g => (P (φ g)).toAddMonoidHom

omit [IsDomain O] [IsPrincipalIdealRing O] in
@[simp]
theorem cochainChainPairing_single₃ (P : C → (A →ₛₗ[ι] ℂ)) {n : ℕ} (φ : (Fin n → Γ) → C) (g : Fin n → Γ) (a : A) :
    evC ι P φ (Finsupp.single g a) = P (φ g) a :=
  Finsupp.liftAddHom_apply_single _ _ _

end ArtinAllFieldsLemmas.CongruenceUnimodularity
