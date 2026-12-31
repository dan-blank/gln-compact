import GaussianModel.MaassForms.RichFields.Stack
import GaussianModel.MaassForms.RichFields.UltraproductSubfields
import GaussianModel.MaassForms.RichFields.SubfieldConstants
import GaussianModel.Foundations.Nullstellensatz.Flat.GenericMaps

namespace Maass.Remote
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Nullstellensatz.Constants Lin.Sub Equiv Set
variable {K F : Lin} [Tensor K] [Tensor F] {ι κ : Type} [Finite ι] [Finite κ] {R S T : Set Site}

theorem exists_perm_into (cS : S.Countable) (cT : T.Countable) (n : R.Infinite) (d : Disjoint S T) (d' : Disjoint S R) :
    ∃ g : Perm Site, (∀ s ∈ S, g s = s) ∧ g '' T ⊆ R := by
  obtain ⟨f, inj⟩ := countable_iff_exists_injOn.1 cT
  obtain ⟨g, e⟩ := Site.exists_extend cT ((Subtype.val_injective.comp n.natEmbedding.injective).comp_injOn inj)
  have l : g '' T ⊆ R := image_subset_iff.2 fun s m => by simp [e s m]
  obtain ⟨k, a, b⟩ := Site.exists_glue₂ cS cT 1 g d (by simpa using d'.mono_right l)
  exact ⟨k, a, (image_congr b).le.trans l⟩

variable (K R) in
structure Spectator where
  u : Label K ℝ
  uniform : u.IsUniform
  «on» : u.In (On R)
  countable : R.Countable

namespace Spectator
variable (U : Spectator K R)

def Stacks (j : SitedFieldEmbedding K F) (X : F.Sub ι) : Prop := ∃ A, Antitone A ∧ (∀ t, On Rᶜ (A t)) ∧ (U.u.image j.toEmb).HasIntegral A X

namespace Stacks
variable {U} [Complete F] {j : SitedFieldEmbedding K F} {X : F.Sub ι}

protected theorem comap (f : Mat κ ι) : U.Stacks j X → U.Stacks j (X.comap f) := fun ⟨_, a, o, h⟩ =>
  ⟨_, fun _ _ l => comap_mono f (a l), fun t => Class.comap _ (o t), h.comap f⟩

protected theorem left (κ : Type) [Finite κ] : U.Stacks j X → U.Stacks j (X.left κ) := fun ⟨A, a, o, h⟩ =>
  ⟨fun t => (A t).left κ, fun _ _ l _ m => mem_left.2 fun k => a l (mem_left.1 m k), fun t => Class.left _ (o t), h.left⟩

protected theorem old [Complete K] (h : U.Stacks j X)
    (w : ∀ g : Perm Site, (∀ s ∈ R, g s = s) → ∀ ε > 0, ∃ Θ, dist X (turn (j Θ) (perm g X)) < ε) : old j.range X := by
  obtain ⟨A, -, o, h⟩ := h
  obtain ⟨T, c, q⟩ := exists_on_of_stronglyMeasurable h.measurable
  refine baseConstantPart_iff.2 fun S cS => (follows_closed ι).closure_subset (Metric.mem_closure_iff.2 fun ε p => ?_)
  obtain ⟨g, f, d⟩ := exists_copy U.countable (c.mono sdiff_subset) cS disjoint_sdiff_right
  obtain ⟨Θ, l⟩ := w g f ε p
  refine ⟨_, Class.pack _ (Class.packAlong _ (follows_of_mem (j.range_self Θ))) (Class.left _ ?_), l⟩
  exact (h.copy g).mem follows_closed (fun V => follows_of_mem (j.range.perm_mem g (j.range_self _)))
    fun t => follows_of_on (On.compl (On.image (On.inter (q t) (o t)) g) d)

end Stacks
end Spectator
end Maass.Remote
