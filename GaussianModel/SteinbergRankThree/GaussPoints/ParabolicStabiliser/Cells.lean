import GaussianModel.SteinbergRankThree.GaussPoints.OrderCalculus.Orders
import GaussianModel.SteinbergRankThree.GaussPoints.Cells.NearlyConstant
import GaussianModel.SteinbergRankThree.GaussPoints.Cells.Image
import GaussianModel.SteinbergRankThree.GaussPoints.Multiplicity.Ideals.TermOrders
import GaussianModel.SteinbergRankThree.GaussPoints.Cells.Image

noncomputable section
namespace SteinbergRankThree.Gauss.Parabolic
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology RankTwoForms RankTwoForms.ValuedField Hodge Fibre
open scoped ENNReal NNReal

variable {F : Lin} [Tensor F] {k : SubField F} {B : Fibre k} {Γ : Cell F} {A : F.Sub Unit} {ε r : ℝ} {σ : SitedFieldEmbedding F F} {y : B.Rat} {w : B.Arc}

variable (k) in
def Follows (Γ : Cell F) (A : F.Sub Unit) (ε : ℝ) : Prop :=
  ∀ (B : Fibre k) (y : B.Rat) (w : B.Arc), ∀ θ > 0, .ofReal (ε * θ) ≤ Γ.order y w → excMod θ (w.j (y.x A)) (w.x A) ≤ ε

namespace Follows
variable (h : Follows k Γ A ε)
include h

theorem map (c : ∀ {ι : Type} [Finite ι] {X : F.Sub ι}, k X → k (σ X)) {τ : SitedFieldEmbedding F F}
    (inv : ∀ {ι : Type} [Finite ι] {X : F.Sub ι}, k X → k (τ X) ∧ σ (τ X) = X) : Follows k (Γ.map σ) (σ A) ε := fun B y w θ p l => by
  have : KeepsPackings ((y.x.comp σ.toPoint).toPPoint k) := ⟨fun ι _ _ =>
    let ⟨Φ, p, m, q⟩ := B.packings.out ι
    ⟨τ Φ, p.hom τ.toHom, (inv m).1, show IsPacking (y.x (σ (τ Φ))) by rwa [(inv m).2, y.const m]⟩⟩
  let B' : Fibre k := { κ := B.κ, c := (y.x.comp σ.toPoint).toPPoint k }
  let y' : B'.Rat := ⟨y.x.comp σ.toPoint, fun _ => rfl⟩
  let w' : B'.Arc := @Arc.mk _ _ _ B'
    { κ := w.κ, j := w.j, x := w.x.comp σ.toPoint, const m := (w.const (c m)).trans (congrArg (w.j ·) (y.const (c m)).symm) } w.valued w.trivial
  refine h B' y' w' θ p (l.trans_eq ?_)
  clear l h
  induction Γ with
  | piece => rfl
  | add _ _ a b => exact congrArg₂ (· + ·) a b
  | inf _ _ a b => exact congrArg₂ min a b
  | smul t _ a => exact congrArg (t • ·) a

end Follows

variable [Complete F]

variable [IsRich F] {G : HaarGroup} {P : Type} [MulAction G P] {S : Surface F G P} (v : S.Var) [v.Pointed] {a b : Letters F} {c d : ℝ}

structure Degree (a : Letters F) (d : ℝ) : Prop where
  finite : a.Finite v.variety
  le : v.H ⬝ a.cls v.variety ≤ d

variable {v}

namespace Degree

theorem mono (h : Degree v a c) (l : c ≤ d) : Degree v a d := ⟨h.finite, h.le.trans l⟩

theorem add (h : Degree v a c) (k : Degree v b d) : Degree v (a + b) (c + d) := ⟨h.finite.add k.finite, by simpa using add_le_add h.le k.le⟩

theorem map {τ} (h : Degree v Γ.letters d) (c : Cell.Carries σ v v τ) : Degree v (Γ.map σ).letters (τ.scale * d) := by
  rw [Cell.letters_map]
  refine ⟨c.finite_letters h.finite, le_of_mul_le_mul_left ?_ τ.scale_pos⟩
  have := (c.toMap.hom v.tower v.tower).cl_dot v.H (Γ.letters.cls v.variety)
  rw [Surface.Var.Map.cl_H, Surface.Var.Map.scale_hom, smul_dot] at this
  grw [c.cls_letters h.finite, this, h.le, sq, mul_assoc]

end Degree

end SteinbergRankThree.Gauss.Parabolic
