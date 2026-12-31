import ArtinConjecture.SolubleLayers.FittingIdeals.Representability.FreeFunctor
import ForMathlib.Compatibility.MemLp
noncomputable section
namespace ArtinSoluble.R.Lift
open Function TensorProduct LinearMap

variable {C : Type} [CommRing C] {J 𝔫 : Ideal C} {E E' E'' X0 X1 X2 Y0 Y1 : Type}
  [AddCommGroup E] [Module C E] [AddCommGroup E'] [Module C E'] [AddCommGroup E''] [Module C E'']
  [AddCommGroup X0] [Module C X0] [AddCommGroup X1] [Module C X1] [AddCommGroup X2] [Module C X2]
  [AddCommGroup Y0] [Module C Y0] [AddCommGroup Y1] [Module C Y1]

theorem rl (d : X0 →ₗ[C] X1) (f : E →ₗ[C] E') (x : X0 ⊗[C] E) :
    d.rTensor E' (f.lTensor X0 x) = f.lTensor X1 (d.rTensor E x) := by
  induction x <;> simp [*]

@[reducible] def h0 (d : X0 →ₗ[C] X1) : Fn C where
  obj E _ _ := ModuleCat.of C (ker (d.rTensor E))
  map := {
    toFun := fun f => (f.lTensor X0).restrict fun x (hx : d.rTensor _ x = 0) => by simp [rl, hx]
    map_add' := fun f g => LinearMap.ext fun x => Subtype.ext congr($(lTensor_add X0 f g) x.1)
    map_smul' := fun a f => LinearMap.ext fun x => Subtype.ext congr($(lTensor_smul X0 a f) x.1) }
  map_id x := Subtype.ext (lTensor_id_apply _ _ x.1)
  map_map f g x := Subtype.ext (lTensor_comp_apply _ g f x.1).symm

structure IsFlatWithVanishingH1 (𝔫 : Ideal C) (d0 : X0 →ₗ[C] X1) (d1 : X1 →ₗ[C] X2) : Prop where
  flat0 : Module.Flat C X0
  flat1 : Module.Flat C X1
  flat2 : Module.Flat C X2
  dd : ∀ x, d1 (d0 x) = 0
  h1 : ∀ (E : Type) [AddCommGroup E] [Module C E], Kills 𝔫 E →
    ∀ x, d1.rTensor E x = 0 → ∃ y, d0.rTensor E y = x

end ArtinSoluble.R.Lift
