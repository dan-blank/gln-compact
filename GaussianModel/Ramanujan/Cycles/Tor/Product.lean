import GaussianModel.Ramanujan.Cycles.Tor.Pullback
import GaussianModel.Ramanujan.Cycles.Tor.Symmetry

noncomputable section
namespace RamanujanBound.Variety
open Function CategoryTheory Test Covering RightExact
variable {k : Type} [Field k] {X : Variety k} {Γ M M' N : Type} [Group Γ] [AddCommGroup M] [Module ℂ M] [AddCommGroup M'] [Module ℂ M']
  [AddCommGroup N] [Module ℂ N] {C : X.Covering Γ} {ρ : Representation ℂ Γ M} {ρ' : Representation ℂ Γ M'} {τ : Representation ℂ Γ N}
  {c : X.Point → M} {c' : X.Point → M'} {V W : X.Mod} {K : X.Chain}

variable (ρ ρ' τ) in
structure Internal where
  map : M →ₗ[ℂ] M' →ₗ[ℂ] N
  equivariant (γ m m') : τ γ (map m m') = map (ρ γ m) (ρ' γ m')

namespace Internal
variable (β : Internal ρ ρ' τ)

@[simps] def flip : Internal ρ' ρ τ := ⟨β.map.flip, fun γ _ _ => β.equivariant γ _ _⟩

def mul : C.Test ρ →ₗ[ℂ] C.Test ρ' →ₗ[ℂ] C.Test τ :=
  Test.extend fun c V => Test.extend fun c' W => altSum (C.of τ fun x => β.map (c x) (c' x)) (V.tor W)

variable [X.Projective] [C.Smooth] (t : C.Test ρ) (t' : C.Test ρ')

end Internal
end RamanujanBound.Variety
