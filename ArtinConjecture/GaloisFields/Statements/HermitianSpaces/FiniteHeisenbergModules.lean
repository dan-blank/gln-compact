import ArtinConjecture.SolubleLayers.Lagrangians.LocalisationFormula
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
end FiniteHeisenbergModule
end Defs

end ArtinGalois.CyclicTateCohomology
