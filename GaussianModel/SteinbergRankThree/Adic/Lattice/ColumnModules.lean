import GaussianModel.SteinbergRankThree.PadicHalfSpace.CoefficientFields
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Data.Matrix.ColumnRowPartitioned

noncomputable section

namespace SteinbergRankThree
open Half Matrix

variable [Datum] {l m n : Type*}

def Entries {T : Type*} [SetLike T Cl] (S : T) (a : Matrix m n Cl) : Prop := ∀ u v, a u v ∈ S

namespace Entries
variable {T : Type*} [SetLike T Cl] [SubringClass T Cl] {S : T} {a b : Matrix m n Cl} {𝕜 : Coef}

theorem zero : Entries S (0 : Matrix m n Cl) := fun _ _ => zero_mem S
theorem add (h : Entries S a) (k : Entries S b) : Entries S (a + b) := fun u v => add_mem (h u v) (k u v)
theorem sub (h : Entries S a) (k : Entries S b) : Entries S (a - b) := fun u v => sub_mem (h u v) (k u v)
theorem mul [Fintype n] {b : Matrix n l Cl} (h : Entries S a) (k : Entries S b) : Entries S (a * b) := fun u v =>
  sum_mem fun w _ => mul_mem (h u w) (k w v)
theorem diagonal [DecidableEq n] {d : n → Cl} (h : ∀ u, d u ∈ S) : Entries S (diagonal d) := fun u v => by
  rw [diagonal_apply]; split_ifs <;> simp [h]
theorem one [DecidableEq n] : Entries S (1 : Matrix n n Cl) := diagonal fun _ => one_mem S
theorem coef (h : Entries 𝕜.int a) : Entries 𝕜 a := fun u v => (h u v).1
end Entries

namespace Half.Coef
variable (𝕜 : Coef)

def columns (a : Matrix m n Cl) : Submodule 𝕜.int (m → Cl) := .span _ (.range a.col)

def lin [Fintype n] (a : Matrix m n Cl) : (n → Cl) →ₗ[𝕜.int] m → Cl := a.mulVecLin.restrictScalars _

@[simp] theorem lin_apply [Fintype n] (a : Matrix m n Cl) (v) : 𝕜.lin a v = a *ᵥ v := rfl

variable (n) in
def cube (c : Cl) : Submodule 𝕜.int (n → Cl) where
  carrier := {v | ∀ u, v u ∈ 𝕜 ∧ ‖v u‖ ≤ ‖c‖}
  zero_mem' := by simp
  add_mem' h k u := ⟨add_mem (h u).1 (k u).1, (IsUltrametricDist.norm_add_le_max ..).trans (max_le (h u).2 (k u).2)⟩
  smul_mem' r v h u := ⟨mul_mem r.2.1 (h u).1, (norm_mul r.1 (v u)).trans_le ((mul_le_of_le_one_left (norm_nonneg _) r.2.2).trans (h u).2)⟩

variable {𝕜} {a : Matrix m n Cl} {M : Submodule 𝕜.int (m → Cl)} {c c' : Cl} {v : m → Cl}

theorem mem_int' : c ∈ 𝕜.int ↔ c ∈ 𝕜 ∧ ‖c‖ ≤ 1 := .rfl

theorem columns_le : 𝕜.columns a ≤ M ↔ ∀ w, a.col w ∈ M := Submodule.span_le.trans Set.range_subset_iff

@[simp] theorem columns_zero : 𝕜.columns (0 : Matrix m n Cl) = ⊥ := bot_unique (columns_le.2 fun _ => rfl)

variable [Fintype n]

theorem sum_smul_col (a : Matrix m n Cl) (x : n → 𝕜.int) : ∑ w, x w • a.col w = a *ᵥ fun w => x w := by
  ext u; simp [mulVec, dotProduct, Subring.smul_def, mul_comm]

theorem mem_columns : v ∈ 𝕜.columns a ↔ ∃ x : n → Cl, (∀ u, x u ∈ 𝕜.int) ∧ a *ᵥ x = v := by
  simp only [columns, Submodule.mem_span_range_iff_exists_fun, sum_smul_col]
  exact ⟨fun ⟨x, e⟩ => ⟨_, fun u => (x u).2, e⟩, fun ⟨x, h, e⟩ => ⟨fun u => ⟨_, h u⟩, e⟩⟩

@[simp] theorem map_columns (a : Matrix m n Cl) (b : Matrix n l Cl) : (𝕜.columns b).map (𝕜.lin a) = 𝕜.columns (a * b) := by
  rw [columns, Submodule.map_span, ← Set.range_comp]; rfl

theorem mem_columns_diagonal [DecidableEq n] {d v : n → Cl} (h : ∀ u, d u ∈ 𝕜) : v ∈ 𝕜.columns (diagonal d) ↔ ∀ u, v u ∈ 𝕜 ∧ ‖v u‖ ≤ ‖d u‖ := by
  simp only [mem_columns, funext_iff, mulVec_diagonal, mem_int']
  refine ⟨fun ⟨x, k, e⟩ u => e u ▸ ⟨mul_mem (h u) (k u).1, ?_⟩, fun k => ⟨v / d, fun u => ⟨div_mem (k u).1 (h u), ?_⟩, fun u => ?_⟩⟩
  · grw [norm_mul, (k u).2, mul_one]
  · simpa using div_le_one_of_le₀ (k u).2 (norm_nonneg _)
  · exact mul_div_cancel_of_imp' fun e => by simpa [e] using (k u).2

theorem columns_smul_one [DecidableEq n] (h : c ∈ 𝕜) : 𝕜.columns (c • 1 : Matrix n n Cl) = 𝕜.cube n c := by
  ext; rw [smul_one_eq_diagonal]; exact mem_columns_diagonal fun _ => h

@[simp] theorem columns_one [DecidableEq n] : 𝕜.columns (1 : Matrix n n Cl) = 𝕜.cube n 1 := by simpa using columns_smul_one (n := n) (one_mem 𝕜)

end Half.Coef

end SteinbergRankThree
