import GaussianModel.FormsAsCovers.MainTheorem.Tempered.Projector.HighestWeight

noncomputable section

namespace FormsAsCovers.Summit.Tempered.Leaf

open Infinity Infinity.Newton Infinity.Tail Finset Asymptotics
open Capelli hiding Mat word Q
open Polynomial (aeval)

variable {n k N i j : ℕ} {ι κ : Type} {H : ℝ}

def rightDerivWord (L : List (Bool × Fin n × Fin n)) : FormOperator n := (L.map fun q => rightD q.1 q.2.1 q.2.2).prod

def smooth (M : Submodule ℂ (ι → Forms n)) (N : ℕ) : Submodule ℂ (ι → Forms n) where
  carrier := {X | ∀ L : List _, L.length ≤ N → (fun a => rightDerivWord L (X a)) ∈ M}
  zero_mem' _ _ := by convert M.zero_mem; simp
  add_mem' x y L l := by simpa using! add_mem (x L l) (y L l)
  smul_mem' c _ x L l := by simpa using! M.smul_mem c (x L l)

def Loses (M : Submodule ℂ (ι → Forms n)) (j : ℕ) (A : ι → FormOperator n) : Prop := ∀ N, ∀ X ∈ smooth M (N + j), (fun a => A a (X a)) ∈ smooth M N

section

variable {M : Submodule ℂ (ι → Forms n)} {A B : ι → FormOperator n} {X : ι → Forms n}

theorem smooth_mono (h : X ∈ smooth M N) (l : j ≤ N := by omega) : X ∈ smooth M j := fun L k => h L (k.trans l)

theorem smooth_le (h : X ∈ smooth M N) : X ∈ M := h [] N.zero_le

theorem loses_sum {s : Finset κ} {A : κ → ι → FormOperator n} (h : ∀ i ∈ s, Loses M j (A i)) : Loses M j fun a => ∑ i ∈ s, A i a := fun N X x => by
  convert sum_mem fun i m => h i m N X x; simp

namespace Loses

variable (h : Loses M j A)
include h

theorem mono (l : j ≤ i := by omega) : Loses M i A := fun N X x => h N X (smooth_mono x)
theorem add (b : Loses M j B) : Loses M j fun a => A a + B a := fun N X x => add_mem (h N X x) (b N X x)
theorem sub (b : Loses M j B) : Loses M j fun a => A a - B a := fun N X x => sub_mem (h N X x) (b N X x)
theorem smul (c : ℂ) : Loses M j fun a => c • A a := fun N X x => Submodule.smul_mem _ c (h N X x)
theorem mul (b : Loses M i B) : Loses M (j + i) fun a => A a * B a := fun N X x => h N _ (b _ X (smooth_mono x))

theorem pow (i : ℕ) : Loses M (j * i) (A · ^ i) := i.rec (fun _ _ => id) fun _ p => p.mul h

end Loses

end

def Solid (M : Submodule ℂ (κ × Datum k H → Forms (k + 2))) : Prop :=
  ∀ X ∈ M, ∀ f : Datum k H → ℂ, (f =O[⊤] fun _ => (1 : ℝ)) → (fun a => f a.2 • X a) ∈ M

theorem Solid.form {M} (s : Solid (κ := κ) M) {L : Matrix _ _ (FormOperator (k + 2))} {u w : Datum k H → Mat (k + 2)} (h : ∀ a b, Loses M j fun _ => L a b)
    (p : ∀ i, Datum.Bd (u · i)) (q : ∀ i, Datum.Bd (w · i)) (c d) : Loses M j fun a => between (u a.2) (w a.2) L c d := by
  simp only [between, Matrix.of_apply]
  exact loses_sum fun a _ => loses_sum fun b _ N X x L l => by simpa using s _ (h a b N X x L l) _ (((p c a).mul (q b d)).congr_right (by simp))

variable {σ : κ × Datum k H → ℝ} {X : κ × Datum k H → Forms (k + 2)}

def model (a : Datum k H) : FormOperator (k + 2) := block (rgt a) (lft a 0 0 + algebraMap ℂ _ k)

end FormsAsCovers.Summit.Tempered.Leaf
