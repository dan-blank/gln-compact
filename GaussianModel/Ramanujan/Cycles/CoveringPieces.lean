import GaussianModel.Ramanujan.Cycles.Basic
import GaussianModel.Ramanujan.Variety.Points.LocalTriviality

noncomputable section
namespace RamanujanBound.Variety
open Function CategoryTheory Covering
variable {k : Type} [CommRing k] {X : Variety k} {Γ M : Type} [Group Γ] [AddCommGroup M] [Module ℂ M] {C : X.Covering Γ}
  {ρ : Representation ℂ Γ M} {B : Type*} [AddCommGroup B] [Module ℂ B] {V : X.Mod} {x : X.Point} {γ : Γ}

namespace Covering.Piece
variable {T U : C.Piece}

def coeff (T : C.Piece) (ρ : Representation ℂ Γ M) (m : M) (x : X.Point) : M := ρ (Classical.epsilon fun γ => (x, γ) ∈ T.pts)⁻¹ m

theorem coeff_of_mem (h : (x, γ) ∈ T.pts) (m : M) : T.coeff ρ m x = ρ γ⁻¹ m := by
  rw [coeff, ← T.unique h (Classical.epsilon_spec (p := fun γ => (x, γ) ∈ T.pts) ⟨γ, h⟩)]

theorem base_subset_dom (T : C.Piece) (m : M) : T.base ⊆ C.dom ρ (T.coeff ρ m) := fun _ ⟨_, h⟩ =>
  ⟨T.mem_Z h, fun _ l => by simp [coeff_of_mem h, coeff_of_mem (T.spec h l)]⟩

variable [IsNoetherianRing X.A]

end Covering.Piece

end RamanujanBound.Variety
