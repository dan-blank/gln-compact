import GaussianModel.FormsAsCovers.MainTheorem.Tempered.Projector.FixedPeriods

noncomputable section

namespace FormsAsCovers.Summit.Tempered.Leaf

open Infinity Infinity.Newton Infinity.Tail Matrix
open Finset hiding mk
open Capelli hiding Mat word Q
open Polynomial (aeval)

variable {n k : ℕ} {H : ℝ} {p : Fin n → ℂ} {x : Point n}

def frozen (p : Fin n → ℂ) (e : Bool) (q : Bool × Option (Fin n)) : FormOperator n :=
  cond q.1 (∑ i, tw e (wV q.2 p i) • (weyl e).ισ i) (∑ i, tw e (perp q.2 p i) • (weyl e).ι (.inl i))

theorem frozen_apply (e q) (X : Forms n) (x) : frozen p e q X x = clL false e (basic q p x) (X x) := by
  obtain ⟨_ | _, j⟩ := q
  · simp [frozen, basic, clL_apply, clAt]; rfl
  · simp [frozen, basic, clL_apply, clAt, weyl_ισ, contractOp_apply, dualFrame, cl, vecMul, dotProduct, smul_sum, sum_smul, smul_smul, gm]; exact sum_comm

theorem frozen_mem (e q) : frozen p e q ∈ ops n := by
  obtain ⟨_ | _, j⟩ := q <;> dsimp only [frozen, cond] <;> refine sum_mem fun i _ => Subalgebra.smul_mem _ ?_ _
  exacts [(within_ops e).ι i, (within_ops e).ισ i]

def Shows (p : Fin n → ℂ) (L : List (Bool × Bool × Option (Fin n))) (X Φ : Forms n) : Prop := ∀ x, x.2.1 = p → contr p x L (X x) = Φ x ∅

theorem Shows.cons {q L} {X Φ : Forms n} : Shows p (q :: L) X Φ ↔ Shows p L (frozen p q.1 q.2 X) Φ := by simp only [Shows, frozen_apply]; rfl

theorem Shows.wirtinger_derivative_eq₂ {X Φ : Forms n} (h : Shows x.2.1 [] X Φ) (m : x ∈ dom n) (v : Point n) (z : v.2.1 = 0) {e} : wirtingerDeriv e X x v ∅ = wirtingerDeriv e Φ x v ∅ := by
  rw [wirtinger_apply_empty _ m, wirtinger_apply_empty _ m]
  exact wirtinger_eq_of_eq_on_line (differentiableAt_pi.1 (X.smooth.diff m) ∅) (differentiableAt_pi.1 (Φ.smooth.diff m) ∅) (fun _ => h _ (by simp [z])) _

theorem Shows.of {L} {X Φ : Forms n} (h : ∀ x ∈ dom n, x.2.1 = p → contr p x L (X x) = Φ x ∅) : Shows p L X Φ := fun x =>
  (em _).elim (h x) fun m _ => by rw [show X x = 0 from X.2.2 x m, show Φ x = 0 from Φ.2.2 x m]; simp

variable (p) in
def shown (L : List (Bool × Bool × Option (Fin n))) (V : Submodule ℂ (Forms n)) : Subalgebra ℂ (FormOperator n × FormOperator n) where
  carrier := {A | ∀ ⦃X Φ⦄, X ∈ V ∧ Shows p L X Φ → A.1 X ∈ V ∧ Shows p L (A.1 X) (A.2 Φ)}
  mul_mem' a b _ _ h := a (b h)
  add_mem' a b _ _ h := ⟨V.add_mem (a h).1 (b h).1, fun x e => (map_add ..).trans congr($((a h).2 x e) + $((b h).2 x e))⟩
  algebraMap_mem' c _ _ h := ⟨V.smul_mem c h.1, fun x e => (map_smul _ c _).trans congr(c • $(h.2 x e))⟩

theorem Shows.right {L} {X Φ : Forms n} (h : Shows p L X Φ) (e i j) : Shows p L (rightD e i j X) (rightD e i j Φ) := by
  induction L generalizing X with
  | cons q L r => rw [cons, ← commute_apply (rightD_comm (ops_le_special (frozen_mem q.1 q.2)) e i j)]; exact r (cons.1 h)
  | nil =>
    refine (traceless_pair (S := shown p [] ⊤) (fun a b X Φ h => ⟨trivial, .of ?_⟩) i j ⟨trivial, h⟩).2
    rintro x m rfl
    simpa [contr, R_apply _ _ _ _ m, ExteriorFockSpace.wedge_apply] using h.2.wirtinger_derivative_eq₂ m (rightField b a x) rfl

end FormsAsCovers.Summit.Tempered.Leaf
