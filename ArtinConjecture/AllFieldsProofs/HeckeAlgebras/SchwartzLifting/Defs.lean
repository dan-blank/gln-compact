import ArtinConjecture.AllFieldsProofs.PadicGroups.SchwartzFunctions.LimitLemma
import ArtinConjecture.AllFieldsProofs.AutomorphicForms.BalancedEigensystems.WeightedDefs
set_option autoImplicit false
open scoped Pointwise TensorProduct Topology
noncomputable section
namespace ArtinAllFieldsProofs.P3_11

variable {G : Type} [Group G] [TopologicalSpace G] {O V M : Type} [CommRing O] [AddCommGroup V] [Module O V]
  [AddCommGroup M] [Module O M]

def SchwartzLifting.tensorCoeffAction (J : Subgroup G) (σ : Representation O J V) (j : J) : V ⊗[O] M →ₗ[O] V ⊗[O] M :=
  TensorProduct.map (σ j) LinearMap.id

def SchwartzLifting.ellTensorId (ell : V →ₗ[O] O) : V ⊗[O] M →ₗ[O] M :=
  (TensorProduct.lid O M).toLinearMap ∘ₗ TensorProduct.map ell LinearMap.id

variable (M) in
def SchwartzLifting.A (J : Subgroup G) (σ : Representation O J V) : Submodule O (G → V ⊗[O] M) where
  carrier := {F | HasCompactSupport F ∧ ∀ g (j : J), F (g * j) = SchwartzLifting.tensorCoeffAction J σ j⁻¹ (F g)}
  zero_mem' := ⟨HasCompactSupport.zero, fun _ _ => (map_zero _).symm⟩
  add_mem' {F F'} hF hF' := ⟨hF.1.add hF'.1, fun g j => by simp only [Pi.add_apply, hF.2 g j, hF'.2 g j, map_add]⟩
  smul_mem' c F hF := ⟨hF.1.mono (Function.support_const_smul_subset c F),
    fun g j => by simp only [Pi.smul_apply, hF.2 g j, map_smul]⟩

def SchwartzLifting.e (N J : Subgroup G) (t : G) (l : ℕ) (ell : V →ₗ[O] O) (F : G → V ⊗[O] M) : G → M := fun g =>
  ∑ᶠ c : N ⧸ J.subgroupOf N, SchwartzLifting.ellTensorId ell (F (g * t ^ l * ((Quotient.out c : N) : G)))

end ArtinAllFieldsProofs.P3_11
