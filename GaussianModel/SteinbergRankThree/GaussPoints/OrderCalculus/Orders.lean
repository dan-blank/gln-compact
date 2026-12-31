import GaussianModel.SteinbergRankThree.GaussPoints.OrderCalculus.Defs
import GaussianModel.SteinbergRankThree.GaussPoints.PointTypes.Basic
import GaussianModel.RankTwo.Foundations.LatticeBases.ReducedTests

noncomputable section
namespace SteinbergRankThree.Gauss
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology RankTwoForms RankTwoForms.ValuedField Hodge
open scoped ENNReal NNReal

variable {F : Lin} [Tensor F] {k : SubField F} {B : Fibre k} {A A' N : F.Sub Unit} {Y Y' : B.κ.Sub Unit} {r r' θ : ℝ} {a b : Letters F}
  {g h : B.Arc → ℝ≥0∞} {I : Type*}

namespace Fibre.Arc
variable {w : B.Arc}

@[simp] theorem ord_down {z : B.Pt} (w : z.fibre.Arc) : w.down.ord r A Y = w.ord r A (z.j Y) := rfl

end Fibre.Arc

namespace Fibre.Order

theorem sum {s : Finset I} {a : I → Letters F} {g : I → B.Arc → ℝ≥0∞} (h : ∀ i ∈ s, B.Order (a i) (g i)) : B.Order (∑ i ∈ s, a i) (∑ i ∈ s, g i) := by
  induction s using Finset.cons_induction with
  | empty => exact zero
  | cons i s n ih => rw [Finset.sum_cons, Finset.sum_cons]; exact (h i (by simp)).add (ih fun j m => h j (by simp [m]))

theorem down (o : B.Order a h) (z : B.Pt) : z.fibre.Order a fun w => h w.down := by
  induction o with
  | zero => exact zero
  | sub n y r => exact sub (B := z.fibre) n ((z.j.mono y).trans (z.const n).ge) r
  | add _ _ x y => exact x.add y
  | smul t _ x => exact x.smul t
  | inf _ _ x y => exact x.inf y
  | mono _ l x => exact x.mono l
  | split p q _ x => exact x.split p q

end Fibre.Order

variable [Complete F] {V : Hodge.Variety F}

namespace Letters.Finite

protected theorem zero : Letters.Finite V 0 := by simp [Letters.Finite]

protected theorem single {X} (h : V.Finite X) (t) : Letters.Finite V (.single X t) := fun _ m =>
  Finset.mem_singleton.1 (Finsupp.support_single_subset m) ▸ h

protected theorem add (x : a.Finite V) (y : b.Finite V) : (a + b).Finite V := fun X m => by
  classical exact (Finset.mem_union.1 (Finsupp.support_add m)).elim (x X) (y X)

protected theorem smul (x : a.Finite V) (t : ℝ≥0) : (t • a).Finite V := fun X m => x X (Finsupp.support_smul m)

protected theorem sum {s : Finset I} {a : I → Letters F} (h : ∀ i ∈ s, (a i).Finite V) : (∑ i ∈ s, a i).Finite V :=
  Finset.sum_induction _ (Letters.Finite V) (fun _ _ => .add) .zero h

end Letters.Finite

theorem Cell.Valid.finite_letters {Γ : Cell F} (v : Γ.Valid V.toPolarised) : Γ.letters.Finite V := by
  induction Γ with
  | piece N A C r => exact .single v.2.2.2.2 _
  | add _ _ p q | inf _ _ p q => exact (p v.1).add (q v.2)
  | smul t _ p => exact (p v).smul t

end SteinbergRankThree.Gauss
