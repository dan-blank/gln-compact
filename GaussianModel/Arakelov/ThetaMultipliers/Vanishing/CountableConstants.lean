import GaussianModel.Arakelov.ThetaMultipliers.Vanishing.ChangeOfRing
import Mathlib.RingTheory.Algebraic.Cardinality
import Mathlib.Algebra.FreeAlgebra.Cardinality

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Arakelov.Theta.Core
open GaussianVarieties GaussianVarieties.Jets Filter
open GaussianVarieties.Heart (Toric toric)

variable {R : Type} [Ring R] [Algebra Qbar R] {r c k : ℕ} {a b e g : ℤ} {U V W : Idx}

def Lifts {tw} (L : Cx (toric R r) tw) (T : Ray (toric R r) c) (p q : ℕ) (g : ℤ) : Prop :=
  ∀ z : Matrix (L.V p) (T.V (q + 1)) _, (toric R r).Maps (tw p) (g + c) z → L.d p * z = 0 → z * T.d (q + 1) = 0 →
    ∃ y : Matrix (L.V p) (T.V q) _, (toric R r).Maps (tw p) g y ∧ L.d p * y = 0 ∧ y * T.d q = z

theorem fine_iff (Θ : Linear R r) (T : Ray (toric R r) c) (l : Θ.bound ≤ a) :
    ((line R r 0).dual Θ.L 0).Fine k a T ↔ ∀ q ≥ k, ∀ g ≥ a + q * c, Lifts Θ.L T 0 q g := by
  have mem {V : Idx} (z : Matrix _ V _) (g) : (∀ j, (z · j) ∈ ((line R r 0).dual Θ.L 0).deg g) ↔ (toric R r).Maps (-1 - (min 0 (r + 2) : ℕ)) g z ∧ Θ.L.d 0 * z = 0 := by
    simp only [Both.mem_dual, forall_and, funext_iff, Both.col_apply, ← Matrix.ext_iff]
    exact and_congr (forall_comm.trans (forall₂_congr fun _ _ => show _ ∈ (toric R r).deg _ ↔ _ by rw [sub_zero]; rfl)) forall_comm
  have mat {V W : Idx} (z : Matrix _ V _) (d : Matrix V W _) (w : Matrix _ W _) :
      ((line R r 0).dual Θ.L 0).mat d (fun j i => z i j) = (fun j i => w i j) ↔ z * d = w := by
    simp only [funext_iff, Right.mat_apply, Finset.sum_apply, ← Matrix.ext_iff]; exact forall_comm
  have this (q g) : ((line R r 0).dual Θ.L 0).Exact (T.d q) (T.d (q + 1)) (fun _ => g) (fun _ => g + c) ↔ Lifts Θ.L T 0 q g :=
    ⟨fun h z m u v => have ⟨y, a, b⟩ := h _ ((mem ..).2 ⟨m, u⟩) ((mat ..).2 v); ⟨fun i j => y j i, and_assoc.1 ⟨(mem ..).1 a, (mat ..).1 b⟩⟩,
      fun h z m v => have m := (mem (fun i j => z j i) _).1 m
        have ⟨y, a, b, c⟩ := h _ m.1 m.2 ((mat ..).1 v); ⟨_, (mem ..).2 ⟨a, b⟩, (mat ..).2 c⟩⟩
  simp only [← this]
  refine ⟨(·.2), .mk ((Both.reg_dual Θ.resolves reg_line (r + 2) 0 (by simp)).mono ?_)⟩
  have := Θ.resolves.pos
  unfold Linear.bound at l; push_cast at l; simp; nlinarith

namespace Descent
variable (S : Subalgebra Qbar R)

def up : Toric S r →+* Toric R r := (Algebra.TensorProduct.map S.val (.id ..)).toRingHom

def down : Toric R r →ₗ[Qbar] Toric S r := S.val.toLinearMap.leftInverse.rTensor _

theorem down_up (f : Toric S r) : down S (up S f) = f := by
  induction f using TensorProduct.inductionOn with
  | add => simp [*]
  | tmul t p => exact congrArg (· ⊗ₜ p) (LinearMap.leftInverse_apply_of_inj (LinearMap.ker_eq_bot.2 Subtype.val_injective) t)

theorem changeCoefficients_mem {R' : Type} [Ring R'] [Algebra Qbar R'] (φ : R →ₗ[Qbar] R') {f} (h : f ∈ (toric R r).deg a) : φ.rTensor _ f ∈ (toric R' r).deg a := by
  obtain ⟨w, rfl⟩ := h
  exact ⟨φ.rTensor _ w, by induction w using TensorProduct.inductionOn <;> simp_all⟩

def Has (m : Matrix U V (Toric R r)) : Prop := (m.map (down S)).map (up S) = m

variable {S} {f : Matrix U V (Toric R r)} {d : Matrix V W (Toric R r)}

theorem maps (h : (toric R r).Maps a b f) : (toric S r).Maps a b (f.map (down S)) := fun i j => changeCoefficients_mem _ (h i j)

theorem ext {m n : Matrix U V (Toric S r)} (h : m.map (up S) = n.map (up S)) : m = n := Matrix.map_injective (Function.LeftInverse.injective (down_up S)) h

variable (R) in
def large : Filter (Subalgebra Qbar R) := .countableGenerate (Set.range fun t => {S | t ∈ S})

instance : CountableInterFilter (large R) := by unfold large; infer_instance

variable (f) in
theorem has : ∀ᶠ S in large R, Has S f := by
  have this (f : Toric R r) : ∀ᶠ S in large R, f ∈ (up S).range := by
    induction f using TensorProduct.inductionOn with
    | add _ _ p q => exact (p.and q).mono fun _ h => add_mem h.1 h.2
    | tmul t p => exact mem_of_superset (CountableGenerateSets.basic ⟨t, rfl⟩) fun _ h => ⟨⟨t, h⟩ ⊗ₜ p, rfl⟩
  exact (eventually_all.2 fun i => eventually_all.2 fun j => this (f i j)).mono fun S h => Matrix.ext fun i j => by obtain ⟨_, e⟩ := h i j; simp [← e, down_up]

theorem splits (h : (toric R r).Splits c a b e f d) : ∀ᶠ S in large R, (toric S r).Splits c a b e (f.map (down S)) (d.map (down S)) := by
  choose u v p q w using h.out
  filter_upwards [has f, has d, eventually_all.2 (has <| u ·), eventually_all.2 (has <| v ·)] with S x y x' y'
  unfold Has at *
  refine ⟨maps h.1, maps h.2, ext (by rw [Matrix.map_mul, x, y, h.3]; simp), fun j => ⟨_, _, maps (p j), maps (q j), ext ?_⟩⟩
  rw [Matrix.map_add _ (map_add _), Matrix.map_mul, Matrix.map_mul, x, y, x', y', w]; simp [Scale.pow, up]

end Descent
end Arakelov.Theta.Core
