import GaussianModel.Ramanujan.Cycles.Degree.Points
import GaussianModel.Ramanujan.Cycles.Degree.Multiplicity
import GaussianModel.Ramanujan.Cycles.Pushforward.Basic
import GaussianModel.Ramanujan.Variety.CechCohomology.ClosedSubscheme

noncomputable section
namespace RamanujanBound.Variety
open Function CategoryTheory Test Covering
variable {k : Type} [Field k] {X Y : Variety k} {Γ M : Type} [Group Γ] [AddCommGroup M] [Module ℂ M]
  {C : X.Covering Γ} {D : Y.Covering Γ} {ρ : Representation ℂ Γ M} {B : Type*} [AddCommGroup B] [Module ℂ B] {φ : X.Point → M →ₗ[ℂ] B}
  {V : X.Mod} {x : X.Point} {y : Y.Point}

variable [X.Projective] [Y.Projective]

theorem Mod.IsCoherentSupportedIn.fwdDiff_euler_eq (o : V.IsCoherentSupportedIn (.Ici x)) {l : List X.G} (e : x.dim ≤ l.length) : l.foldr fwdDiff V.euler 0 = x.mult V * x.number l := by
  let T := Covering.trivial X Unit x.ideal
  have o' : V.IsCoherentSupportedIn (T.dom (.trivial ℂ Unit ℂ) fun _ => 1) := o.mono fun y l => ⟨l, fun _ _ => rfl⟩
  have c : T.Compatible (.trivial ℂ Unit ℂ) fun _ => .id := compatible_const fun _ _ => rfl
  have z := prod_chern_mem_below (j := 0) l (below_mono (by omega) (of_sub_gen o' o.supp))
  rw [below_zero, Submodule.mem_bot, map_sub, sub_eq_zero] at z
  have d := c.degree_prod_chern o' (b := 1) (fun _ _ => rfl) fun y m => (Point.dim_anti (o.supp m)).trans e
  rw [z, map_nsmul, map_nsmul, c.degree_prod_chern_gen (le_refl x.ideal) e] at d
  exact Int.cast_injective (α := ℂ) (by simpa using d.symm)

end RamanujanBound.Variety
