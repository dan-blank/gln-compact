import GaussianModel.FormsAsCovers.MainTheorem.Robustness.QuotientComparison.TestFunctional.ModuleSequence

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace FormsAsCovers.Summit.Generic
open CategoryTheory Limits RamanujanBound RamanujanBound.Axes FormsAsCovers.Language Transport Filter Topology Finset GenericFibreTheory.Rational Robustness.Ranks
open Language.Thick (coh)
open Transport.Frame (rowModuleFunctor irreg)
open scoped ENNReal NNReal
local notation "𝔤" => Grand.ParametrisedFamilies.gauge _
variable {G B S : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜] {r K : ℕ} {𝔸 : Axes 𝒜 r} {η δ : ℝ} [Module ℝ G]

theorem error_comp_le {R : Type} [Ring R] [BigLength R] {A C E : ModuleCat.{0} R} (f : A ⟶ C) (g : C ⟶ E) (a : elen A ≠ ∞) (c : elen C ≠ ∞) : error (f ≫ g) ≤ error f + error g := by
  have key : erank f + erank g ≤ erank (f ≫ g) + elen C := by
    rw [erank_gauge, erank_gauge, erank_gauge, elen_eq_top_bot, ← QuaternionForms.Gauge.map_add_ker _ g.hom f.hom.range, ← QuaternionForms.Gauge.range_add_ker _ g.hom, ModuleCat.hom_comp, LinearMap.range_comp,
      add_assoc, add_comm _ (𝔤 g.hom.range ⊥)]
    gcongr; exact inf_le_right
  have fin := ne_top_of_le_ne_top a (imageLength_le_src (f ≫ g))
  replace key := ENNReal.toReal_le_add key fin c
  rw [ENNReal.toReal_add (ne_top_of_le_ne_top a (imageLength_le_src _)) (ne_top_of_le_ne_top c (imageLength_le_src _))] at key
  simp only [error]; linarith only [key]

theorem Scale.Reads.pull [NeZero r] {ι : Type} {A : Rich 𝔸} {D : Scale ι A} {R : ι → Type} [∀ i, Ring (R i)] [∀ i, Algebra ℚ (R i)] [∀ i, BigLength (R i)]
    {V W : ∀ i, GrMod 𝒜 (ModuleCat.{0} (R i))} {x} (h : D.Reads η V x) (pos : 0 ≤ δ) (k : ∀ᶠ i in D.𝒰, Casts (W i) (V i) (D.κ i) (D.h i) (reach r) δ) : D.Reads (δ + η) W x := by
  obtain ⟨M, Q, deep, near⟩ := h
  have le := le_add_of_nonneg_left (a := η) pos
  refine ⟨M, Q, deep, ?_⟩
  filter_upwards [near, k] with i ⟨⟨c, g, y⟩, n, e⟩ ⟨a, f, z⟩
  exact ⟨⟨a, f.comp g, fun n m => (error_comp_le (f.app (rung m)) (g.app (rung m)) (a (rung m).2) (c (rung m).2)).trans (add_le_add (z n m) (y n m))⟩,
    ⟨n.has, n.roof.mono le, fun j m => (n.irreg j m).trans le⟩, e⟩

end FormsAsCovers.Summit.Generic
