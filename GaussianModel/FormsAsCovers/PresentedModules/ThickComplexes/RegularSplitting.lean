import GaussianModel.FormsAsCovers.PresentedModules.ThickComplexes.ThickPart

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace FormsAsCovers.Language.Thick
open CategoryTheory Limits RamanujanBound Filter Topology GenericFibreTheory.Test
open FormsAsCovers.Shear.Good (Short)
open FormsAsCovers.Sheaf (KoszulIndex)
attribute [local instance] Abelian.hasFiniteBiproducts

abbrev generic : Filter ℝ := 𝓝[>] 0 ⊓ cocountable

instance : generic.NeBot := (nhdsGT_basis 0).inf_neBot_iff.2 fun _ p _ m => by
  by_contra! e
  exact p.not_ge (Cardinal.Real.Ioo_countable_iff.1 ((mem_cocountable.1 m).mono (Set.disjoint_iff_inter_eq_empty.2 e).subset_compl_right))

variable {G B S : Type} [AddCommGroup G] [Ring B] [SetLike S B] {𝒜 : G → S} {h g : G} [DecidableEq G] [AddSubgroupClass S B] [GradedRing 𝒜]
  {C : Type*} [Category C] [Abelian C] {δ ε : ℝ} {X Y Z : GrMod 𝒜 C} {r n : ℕ} {𝔸 : Axes 𝒜 r} (M : GrMod 𝒜 C) (y : Fin n → Subring.center B)

def gen (a b : G) : (⨁ fun _ : Fin n => M.obj a) ⟶ M.obj b := biproduct.desc (M.act a b <| y ·)

@[reassoc] theorem gen_map (f : X ⟶ Y) (a b) : (biproduct.map fun _ => f.app a) ≫ gen Y y a b = gen X y a b ≫ f.app b := by ext; simp [gen]

variable [Module ℝ G] {y}

namespace Narrow
variable {N : Narrow 𝒜 h}
section
variable [SemiLength C] {M} {c d : G}

theorem OntoAt.gen (k : N.OntoAt M c) (m : ∀ i, (y i).1 ∈ 𝒜 (d - c)) (p : 0 < ε) :
    ∀ᶠ δ in 𝓝[>] 0, ∀ s ∈ N.sec δ, rank (gen M y c d) ≤ rank (M.act (d - δ • h) d s) + ε := by
  obtain ⟨η, q, l⟩ := exists_pos_mul_lt p n
  filter_upwards [k η q] with δ k s i
  have := rank_sylvester (biproduct.map fun _ => M.act (c - δ • h) c s) (Thick.gen M y c d)
  rw [show _ ≫ Thick.gen M y c d = Thick.gen M y (c - δ • h) (d - δ • h) ≫ M.act _ d s from biproduct.hom_ext' _ _ fun j => by
    simpa [Thick.gen] using act_comm M (Subring.mem_center_iff.1 (y j).2 s) (mem_sub (a := c - δ • h) (b := c) i) (by simpa using m j) d] at this
  simp at this
  linear_combination this + l + (n : ℝ) * k s i + rank_comp_le_right (Thick.gen M y (c - δ • h) (d - δ • h)) (M.act _ d s)

end

variable [Length C] [CauchyComplete C] (N g) (fac : Factors h 𝔸)
include fac

end Narrow
end FormsAsCovers.Language.Thick
