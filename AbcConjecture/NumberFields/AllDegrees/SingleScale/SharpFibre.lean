import AbcConjecture.NumberFields.AllDegrees.SingleScale.SharpFibreWeights
import AbcConjecture.NumberFields.AllDegrees.SingleScale.SharpFibreInequalities
import AbcConjecture.Foundations.Heights.TameOperations.RoundingAndShifts
import AbcConjecture.Foundations.Heights.FiberClasses.Reduction

open scoped NNReal BigOperators
noncomputable section
namespace AbcNumberFields.DegreeFree.Layer
open AbcFoundations AbcFoundations.Heights HCone Hadamard
open AbcNumberFields.E (IVar IsConfiguration₂ Off mvF HatAt)
open AbcNumberFields.E.Scale (app)

namespace LiftSharp
variable {A : Host} {n : ℕ} {S : Window A n} {P : A.FieldPair} {𝒜 : Type} [Fintype 𝒜] [DecidableEq 𝒜] {w : 𝒜 → A.O} {j : Fin n}
  {K : ℕ} {N : Fin (K + 2) → ℤ} {s : A.O} {E : Hat A n P (𝒜 ⊕ 𝒜)} {u y : Fin (K + 2) → (A.res P).M.F} {x : (A.res P).M.F}
  {e : ℝ} (hP : P ∈ S.W) (unif : Unif fun ω α => E α ω) (frame : FrameAt P (plane w 0))
  (inj : Function.Injective fun v => (N v : ZMod P.1)) (unit : ∀ v, IsUnit (P.2 s - (N v : Witt P.1)))
  (hd : ∀ v, dist (y v) (S.pt (plane w (N v)) (planeWeight j) P E) ≤ e) (hu : ∀ v, dist (u v) (share v • y v) ≤ 2)
  (hx : dist x (hS P.1 (fun v => ptK (N v : ZMod P.1)) u (residuePoint (P.2 s))) ≤ 1)
include hP unif frame inj unit hd hu hx

theorem dist_fibre_le : dist x ((∑ v : Fin (K + 2), share v) • S.pt (plane w s) (planeWeight j) P E) ≤
    (2 + K / 2) * e + (1 + 2 * (K + 2) + √(2 * S.κ)) := by
  have exact := (S.cont P hP).fibre E _ j K N share (P.2 s) unif frame inj unit (if_pos (by simp)) (if_pos (by simp))
    fun v => by unfold share; split_ifs <;> norm_num
  simp only [← map_intCast P.2, ← map_plane] at exact
  have lip := (hS_lip (A.res P).mass P.1 (N := fun v => ptK (N v : ZMod P.1)) (FiberClasses.primeFieldPoint_injective.comp inj) u
    (fun v => share v • S.pt (plane w (N v)) (planeWeight j) P E) (residuePoint (P.2 s))).1
  have sum : ∑ v, dist (u v) (share v • S.pt (plane w (N v)) (planeWeight j) P E) ≤ (2 + K / 2) * e + 2 * (K + 2) := by
    refine (Finset.sum_le_sum (g := fun v : Fin (K + 2) => (share v : ℝ) * e + 2) fun v _ => ?_).trans_eq ?_
    · have tri := dist_triangle (u v) (share v • y v) (share v • S.pt (plane w (N v)) (planeWeight j) P E)
      rw [HCone.dist_smul] at tri
      linarith [hu v, mul_le_mul_of_nonneg_left (hd v) (share v).coe_nonneg]
    · rw [Finset.sum_add_distrib, ← Finset.sum_mul, sum_share]
      simp
      ring
  exact (dist_triangle4 _ _ _ _).trans ((add_le_add (add_le_add hx (lip.trans sum)) exact).trans_eq (by ring))

theorem le_nrm_mul (half : HalfLabels) {r ρ : ℝ} (r0 : 0 < r) (he : 2 * e ≤ r) (hy : ∀ v, nrm (y v) = ρ)
    (hr : ∀ t, nrm (S.pt (plane w t) (planeWeight j) P E) = r ∧ (S.pt (plane w t) (planeWeight j) P E).mean = 0) :
    r * ((2 + K / 2) * ρ - 2 * (K + 2) - 4 * e - 1) - K * e ^ 2 - S.κ ≤ nrm x.ctr * r := by
  have hm : AbcFoundations.mass ((A.res P).M.Sub Unit) = 1 := (A.res P).mass
  have curve := (S.cont P hP).curve E _ (planeWeight j) (fun _ : Unit => false) (fun _ => true) (K + 2) N u (P.2 s) unif frame
    (by rintro (_ | _) (_ | _) h <;> simp_all) (fun _ => interlace j) inj unit
  simp only [← map_intCast P.2, ← map_plane, mass_sub, Finset.univ_unique, Finset.sum_singleton] at curve
  have curve' : ∑ v, r * (r - dist (u v) (S.pt (plane w (N v)) (planeWeight j) P E)) - S.κ ≤
      ip (hS P.1 (fun v => ptK (N v : ZMod P.1)) u (residuePoint (P.2 s))) (S.pt (plane w s) (planeWeight j) P E) :=
    (hr 0).1 ▸ curve
  have labels := sum_labels_ge half r0 he (fun v => (hr (N v)).1) hy hd hu
  have near := product_sub_product_le (S.pt (plane w s) (planeWeight j) P E)
    (hS P.1 (fun v => ptK (N v : ZMod P.1)) u (residuePoint (P.2 s))) x
  have cs := (abs_le.1 (abs_coneInner_le x.ctr (S.pt (plane w s) (planeWeight j) P E).ctr)).2
  have c₂ := mul_le_mul_of_nonneg_left ((Fil.norm_centered_le hm _).trans_eq (hr s).1) (nrm_nonneg x.ctr)
  rw [Fil.inner_centered_centered hm, (hr s).2, mul_zero, sub_zero, coneInner_comm] at cs
  rw [(hr s).1, dist_comm, coneInner_comm] at near
  linarith [mul_le_mul_of_nonneg_left hx r0.le]
end LiftSharp
open LiftSharp

end AbcNumberFields.DegreeFree.Layer
