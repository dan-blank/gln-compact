import GaussianModel.SteinbergRankThree.Descent.RuledSurface.Comparison.HullsOverExtensions
import GaussianModel.SteinbergRankThree.Descent.RuledSurface.Comparison.Hulls

noncomputable section
namespace SteinbergRankThree.Descent.Base.Ruling
open GaussianFoundations GaussianFoundations.Galois Maass Hodge Hodge.Variety Filter
open RankTwoForms (Fun)
variable {G : HaarGroup} {A : Base G} {B C E : A.Over} (R : B.Ruling) (f : B.Hom C) {T : RankTwoForms.Surf C.k} (c : R.surf.IsChange T f.emb)
  {ι : Type} [Finite ι]

@[irreducible] def same : Same C.V ⟨C.k, T⟩ := (R.link f c).same

theorem same_eq : R.same f c = (R.link f c).same := by unfold same; rfl

@[simp] theorem same_const (X : C.k.Sub ι) : (R.same f c).emb (C.const X) = Fun.const _ X := by rw [same_eq]; exact (R.link f c).emb_const X
theorem same_fn {X : B.Ω.Sub ι} (x : B.v.field X) : (R.same f c).emb (f.fn.emb X) = Fun.map f.emb (R.emb X) := by
  rw [same_eq]; exact Compare.change_fn R f c x

include c in
theorem exists_same : ∃ σ : Same C.V ⟨C.k, T⟩, (∀ (ι : Type) [Finite ι] (X : C.k.Sub ι), σ.emb (C.const X) = Fun.const _ X) ∧
    ∀ (ι : Type) [Finite ι] (X : B.Ω.Sub ι), B.v.field X → σ.emb (f.fn.emb X) = Fun.map f.emb (R.emb X) :=
  ⟨R.same f c, fun _ _ => R.same_const f c, fun _ _ _ => R.same_fn f c⟩

end SteinbergRankThree.Descent.Base.Ruling
