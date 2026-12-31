import GaussianModel.SteinbergRankThree.LineBundles.IntersectionForm.Quotient.ForestDimension
import GaussianModel.SteinbergRankThree.LineBundles.IntersectionForm.Quotient.ForestSupport
import GaussianModel.SteinbergRankThree.LineBundles.IntersectionForm.Quotient.SurfaceForm
import GaussianModel.SteinbergRankThree.Picard.WildClass.Trees.Ranks.Main

noncomputable section
namespace SteinbergRankThree.Bundles
open GaussianFoundations Maass RankTwoForms Half Lam Curves Filter Finset

variable [Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {A I κ : Type} [Fintype A] [Fintype I]
  [DecidableEq I] {D : ThickGraphForest σ A κ} {w : A → ℝ} {E : Finset κ}

theorem ThickGraphForest.T_mono_eq (D : ThickGraphForest σ A κ) (L : Label K (A → Hs) (A → Γ) (A → G)) (j ρ F) :
    L.T j (ρ * D.mono F) = L.T j (ρ * ∏ e ∈ F, graphWeight (D.parent e) (D.child e) (D.ψ e)) := by
  induction F using cons_induction generalizing ρ with
  | empty =>
    have k {C θ θ'} (c : Close C θ θ') : L.T j (ρ * θ) ≤ L.T j (ρ * θ') := inf_le_inf_left _ (Submodule.span_le.2 fun s (l : L.Le s _) =>
      Cuts.mem_span_le.2 ⟨C, l.mono fun _ => Eventually.mono c fun i c g _ z _ => (mul_le_mul_right (c g z).1 _).trans_eq (mul_left_comm ..)⟩)
    obtain ⟨C, c⟩ := D.close
    simpa only [ThickGraphForest.mono, prod_empty, mul_one] using (k c).antisymm (k c.symm)
  | cons e F n h =>
    rw [prod_cons, ← mul_assoc, ← h, mul_right_comm, ← gapWeight_hsMap, ← (D.isEdge e).T_eq, mul_assoc, ThickGraphForest.mono, prod_cons, mul_left_comm D.top,
      mul_comm (D.edge e)]; rfl

variable [TatePeriod] [DecidableEq A] [DecidableEq κ] {τ : Twist K} [τ.Sound] {Z : τ.Stage I}

namespace Twist.Stage.Row

variable (R : Z.Row A) (h : D.Wide w)

variable (E) in
abbrev tree : NefGradedModule (weights I) (UnitBallSubring₆ K) := (R.sum h {∅}).modulo (R.sum h (E.image ({·})))

variable (D E) in
def shadow : Set (Tr I (I × Fin 2) × Pt I (I × Fin 2)) := (Map.pull R.active id).pt '' D.tube (I × Fin 2) E

variable {R h} {n : ℕ}

theorem top_eq_zero {Φ} (t : (R.tree E h).IsTop (n := n) Φ) (δ : (weights I).Vert) (o : 0 ≤ δ) (z : ∀ x ∈ R.shadow D E, δ.1 x.1 x.2 = 0) : Φ δ = 0 :=
  (R.misses h o fun p m => z _ ⟨p, m, rfl⟩).eq_zero o t

theorem isTopForm {Φ} (t : (R.tree E h).IsTop (n := n + 2) Φ) {ω : Fin n → _} (o : ∀ i, ω i ∈ (weights I).nef) :
    IsTopForm (polar I (I × Fin 2)) (R.shadow D E) ((power I).surfaceForm Φ ω) := Fibred.isTopForm t o (top_eq_zero t)

end SteinbergRankThree.Bundles.Twist.Stage.Row
