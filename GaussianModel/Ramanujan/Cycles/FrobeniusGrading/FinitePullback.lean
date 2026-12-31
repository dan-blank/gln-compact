import GaussianModel.Ramanujan.Cycles.Degree.FiniteMapDegree
import GaussianModel.Ramanujan.Cycles.FrobeniusGrading.Grading

noncomputable section
namespace RamanujanBound.Variety
open Function CategoryTheory Test Covering
variable {k : Type} [Field k] {X Y : Variety k} [X.Projective] [Y.Projective] {Γ M : Type} [Group Γ] [AddCommGroup M] [Module ℂ M]
  {C : X.Covering Γ} {D : Y.Covering Γ} {ρ : Representation ℂ Γ M} {B : Type*} [AddCommGroup B] [Module ℂ B] {φ : X.Point → M →ₗ[ℂ] B}
  {x : X.Point} {y : Y.Point} {j : ℕ} {t : C.Test ρ}

namespace Covering.Hom
variable (f : D.Hom C) [f.Linear] [f.Finite]

variable [X.Integral] [C.Smooth] [D.Smooth] [Y.Integral] (s : Surjective f.pt)
include s

theorem flatOn_of_finite : f.FlatOn D.Z :=
  Smooth.regularAlong.flatOn f.toMap (fun _ z => Smooth.regularAlong _ (f.mem_Z.1 z)) fun _ _ _ _ _ => by simpa using f.dim_le_of_surjective s

theorem degree_pull (c : C.Compatible ρ φ) (h : t ∈ C.below ρ 1) : degree (fun y => φ (f.pt y)) (f.pull t) = f.degreeAt Y.generic • degree φ t := by
  refine below_le (H := LinearMap.eqLocus (degree (fun y => φ (f.pt y)) ∘ₗ f.pull) (f.degreeAt Y.generic • degree φ)) (fun x z d m => ?_) h
  have max := Point.dim_eq_zero.1 (Nat.lt_one_iff.1 d)
  have o := x.over.on_dom (mem_dom_spread (ρ := ρ) z m)
  have flat := f.flatOn_of_finite s
  rw [LinearMap.mem_eqLocus, LinearMap.comp_apply, LinearMap.smul_apply]
  rw [c.degree_gen z, gen_eq_of z, f.pull_of_acyclic o (f.rightExact.acyclic_of_injOn flat _),
    (c.comap f).degree_of (V := f.toMap.pull x.sheaf) (b := φ x m) ((f.finOn_tor o).each 0) fun y h => by
      rw [Function.comp_apply, ← max.eq_of_le (x.over.on.supp (f.supp_pull_subset _ h)), spread_self z],
    f.euler_pull_sheaf s max (flat.mono fun y (e : f.pt y = x) => f.mem_Z.2 (e ▸ z)), mul_smul, natCast_zsmul]

theorem degreeOn_pull_of_finite (z : X.generic ∈ C.Z) (h : t ∈ C.below ρ 1) :
    D.degreeOn ρ Y.generic (f.pull t) = f.degreeAt Y.generic • C.degreeOn ρ X.generic t := by
  rw [← f.degree_pull s (compatible_move z fun x _ => generic_le x) h]
  simp only [degreeOn, f.move_eq (f.mem_Z.2 (f.pt_generic s ▸ z)) (generic_le _), f.pt_generic s]

end Covering.Hom
end RamanujanBound.Variety
