import ArtinConjecture.GaloisFields.Statements.HermitianSpaces.TateCohomologyCyclic
set_option autoImplicit false
noncomputable section
namespace ArtinGalois.CyclicTateCohomology
open Finset TensorProduct Module ArtinSoluble.T.Weil
open scoped Classical

structure HeisenbergCentralCharacter (F O : Type) [Field F] [StarRing F] [CommRing O] where
  χ : AddChar F O
  real : ∀ a, star a = a → χ a = 1
  unit : ∃ a, IsUnit (χ a - 1)

section Defs
variable {F O : Type} [Field F] [StarRing F] [Fintype F] [Quad F] [CommRing O]
structure FiniteHeisenbergModule (V Ω : Type) [AddCommGroup V] [Module F V] [Herm F V] [AddCommGroup Ω] [Module O Ω] (ψ : HeisenbergCentralCharacter F O) where
  ρ : V → End O Ω
  zero : ρ 0 = 1
  mul : ∀ x y, ρ x * ρ y = ψ.χ (Herm.form x y) • ρ (x + y)
variable (F) in
def qq : ℕ := Nat.card (unitary F) - 1
variable {V V' Ω Ω' : Type} [AddCommGroup V] [Module F V] [Herm F V] [Fintype V] [AddCommGroup V'] [Module F V'] [Herm F V'] [Fintype V']
  [AddCommGroup Ω] [Module O Ω] [AddCommGroup Ω'] [Module O Ω'] {ψ : HeisenbergCentralCharacter F O}
namespace FiniteHeisenbergModule
variable (H : FiniteHeisenbergModule V Ω ψ)
def Std (_H : FiniteHeisenbergModule V Ω ψ) : Prop := Module.Free O Ω ∧ Module.Finite O Ω ∧ finrank O Ω = qq F ^ finrank F V
def lift (g : Uni F V) : End O Ω :=
  Ring.inverse ((-(qq F : O)) ^ (finrank F V + finrank F (LinearMap.ker (g.1.toLinearMap - LinearMap.id)))) • ∑ x, H.ρ (g.1 x) * H.ρ (-x)
def fixed (L : Submodule F V) : Submodule O Ω := ⨅ x : L, LinearMap.ker (H.ρ x - 1)
def tensor (H' : FiniteHeisenbergModule V' Ω' ψ) : FiniteHeisenbergModule (V × V') (Ω ⊗[O] Ω') ψ :=
  ⟨fun x => map (H.ρ x.1) (H'.ρ x.2), by simp [H.zero, H'.zero, TensorProduct.map_one], fun x y => by
    rw [← TensorProduct.map_mul, H.mul, H'.mul, form_prod, AddChar.map_add_eq_mul, TensorProduct.map_smul_left,
      TensorProduct.map_smul_right, smul_smul]; rfl⟩
end FiniteHeisenbergModule
end Defs

end ArtinGalois.CyclicTateCohomology
