import GaussianModel.FormsAsCovers.GenericFibre.RationalModel.ApproximateIsomorphisms
import GaussianModel.FormsAsCovers.RankModules.Charts.HomologicalFunctor
import GaussianModel.FormsAsCovers.HallTheorem.NaturalSubspaces
import GaussianModel.FormsAsCovers.ShearedStability.GoodSheaves.AdditiveBounds
import GaussianModel.Ramanujan.Field.Brackets.LinearAlgebraOfObject
import GaussianModel.Ramanujan.LengthCategory.Homology

noncomputable section
namespace FormsAsCovers.GenericFibreTheory
open CategoryTheory Limits RamanujanBound RamanujanBound.OfObject GaussianFoundations FormsAsCovers.Tuples FormsAsCovers.Labels
open GaussianFoundations.Laurent (Op Products)
open FormsAsCovers.Tuples.Stable (exc_img_eq_exc_pre exc_img_img_le)

variable {C : Type} [SmallCategory C] [Abelian C] {A B T Y : C}

def span (f : A ⟶ Y) : (lin Y).Sub Unit := ⟨(ev fun _ => f).range, A, _, fun _ => .rfl⟩

theorem mem_span {f : A ⟶ Y} {x} : x ∈ span f ↔ ∃ z, ap f z = x () := exists_congr fun _ => funext_iff.trans Unique.forall_iff

theorem exists_span (X : (lin Y).Sub Unit) : ∃ (A : C) (f : A ⟶ Y), span f = X :=
  have ⟨A, f, h⟩ := exists_spans X; ⟨A, f (), SetLike.ext fun x => (h x).symm⟩

theorem img_span (f : A ⟶ Y) (u : Y ⟶ Y) : img (op u) (span f) = span (f ≫ u) := SetLike.ext fun _ => by
  simp only [mem_img, mem_span, exists_exists_eq_and, ← ap_ap]; rfl

variable (Y) in
def chart : Chart Y (lin Y) where
  op := hom
  sub := span
  sub_id := top_unique fun x _ => mem_span.2 ⟨x (), ap_id _⟩
  sub_comp f u := (img_span f u).symm
  sub_comp_le g f x m := have ⟨z, e⟩ := mem_span.1 m; mem_span.2 ⟨ap g z, by simpa⟩
  sub_add_le f g x m := by
    obtain ⟨z, e⟩ := mem_span.1 m
    rw [show x = (fun _ => ap f z) + fun _ => ap g z from funext fun _ => by simpa using e.symm]
    exact add_mem (le_sup_left (a := span f) (mem_span.2 ⟨z, rfl⟩)) (le_sup_right (b := span g) (mem_span.2 ⟨z, rfl⟩))

variable [Length C]

instance instRankedLinOfFactLtRealOfNatLen [p : Fact (0 < len Y)] : Ranked (lin Y) := ranked p.out

variable [Fact (0 < len Y)]

theorem rk_span (f : A ⟶ Y) : rk (span f) = RamanujanBound.rank f / len Y := 
  .trans (dite_eq_left (c := Finite Unit) inferInstance) (congrArg (· / len Y) (size_unit f fun _ => mem_span))

theorem excess_span₂ (f : A ⟶ Y) (g : B ⟶ Y) : exc (span f) (span g) = (RamanujanBound.rank (biprod.desc f g) - RamanujanBound.rank g) / len Y := by
  rw [sub_div, ← rk_span, ← rk_span]; exact congrArg (rk · - _) ((chart Y).sub_desc f g).symm

theorem excess_span_eq_rank_div_len (f : A ⟶ Y) (g : B ⟶ Y) : exc (span f) (span g) = RamanujanBound.rank (f ≫ cokernel.π g) / len Y := by
  have a := rank_frobenius biprod.inr (biprod.desc f g) (cokernel.π g)
  have b := rank_sylvester (biprod.desc f g) (cokernel.π g)
  rw [show biprod.desc f g ≫ cokernel.π g = biprod.fst ≫ f ≫ cokernel.π g by apply biprod.hom_ext' <;> simp] at a b
  rw [rank_epi_comp, rank_of_epi (cokernel.π g), len_cokernel] at b
  simp at a
  rw [excess_span₂]; congr 1; linarith

def IsPull {P Q Y : C} (p : Q ⟶ P) (a : P ⟶ Y) (u : A ⟶ Y) : Prop := ∀ z, (∃ y, ap u y = ap a z) ↔ ∃ t, ap p t = z

omit [Length C] in
theorem IsPull.le {P Q Y : C} {p : Q ⟶ P} {a : P ⟶ Y} {u : A ⟶ Y} (h : IsPull p a u) (f : Y ⟶ T) : span (p ≫ a ≫ f) ≤ span (u ≫ f) := fun x m => by
  obtain ⟨t, e⟩ := mem_span.1 m
  obtain ⟨y, k⟩ := (h _).2 ⟨t, rfl⟩
  exact mem_span.2 ⟨y, by rw [← e, ← ap_ap, k]; simp⟩

variable {D : Type*} [Category D] [Preadditive D] (H : D ⥤ C) [H.Additive] {N : D}

structure Denominator {O : C} (f : O ⟶ T) (g : H.obj N ⟶ T) (e : ℝ) where
  B : D
  a : B ⟶ N
  X : C
  t : X ⟶ O
  s : X ⟶ H.obj B
  eq : t ≫ f = s ≫ H.map a ≫ g
  left : len O ≤ RamanujanBound.rank t + e
  right : len (H.obj B) ≤ RamanujanBound.rank s + e

variable {H} in
def Denominator.Has {O : C} {f : O ⟶ T} {g : H.obj N ⟶ T} {e} (d : Denominator H f g e) (x : O ⟶ O) : Prop := ∃ b, d.t ≫ x ≫ f = d.s ≫ H.map b ≫ g

end FormsAsCovers.GenericFibreTheory
