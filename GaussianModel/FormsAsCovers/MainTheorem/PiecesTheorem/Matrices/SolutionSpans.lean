import GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Matrices.Presentation

noncomputable section
namespace FormsAsCovers.Summit.Prime.Yoneda
open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Filter Topology Matrix

variable {K Ω E α γ M N : Type} [OpField K] [OpField Ω] [Fintype α] [Fintype γ] [AddCommGroup M] [Module Kᵐᵒᵖ M] [AddCommGroup N] [Module Kᵐᵒᵖ N]

def solve (f : α → α → M →ₗ[Kᵐᵒᵖ] N) (o : α) : Submodule Kᵐᵒᵖ M := (blocks f).ker.map (.proj o)

theorem mem_solve {f : α → α → M →ₗ[Kᵐᵒᵖ] N} {o x} : x ∈ solve f o ↔ ∃ v : α → M, (∀ a, ∑ b, f a b (v b) = 0) ∧ v o = x := by simp [solve, funext_iff, blocks_apply]

def mass (X : Submodule Kᵐᵒᵖ M) : ℝ := (Rk X ⊥).toReal

section
variable [Module.Finite Kᵐᵒᵖ M] {X Y : Submodule Kᵐᵒᵖ M}

theorem Rk_finite (X Y : Submodule Kᵐᵒᵖ M) : Rk X Y ≠ ⊤ := ne_top_of_le_ne_top (Rk_ne_top Module.Finite.fg_top Y) (Rk.mono_left le_top)

theorem mass_mono (l : X ≤ Y) : mass X ≤ mass Y := ENNReal.toReal_mono (Rk_finite _ _) (Rk.mono_left l)

theorem mass_sub (l : X ≤ Y) : mass Y - mass X = (Rk Y X).toReal := by rw [mass, ← Rk.add_of_le l bot_le, ENNReal.toReal_add (Rk_finite _ _) (Rk_finite _ _), mass, add_sub_cancel_right]

theorem mass_map (f : M →ₗ[Kᵐᵒᵖ] N) (X : Submodule Kᵐᵒᵖ M) : mass (X.map f) + mass (X ⊓ f.ker) = mass X :=
  (ENNReal.toReal_add (Rk.map_bot f X ▸ Rk_finite _ _) (Rk_finite _ _)).symm.trans (congrArg _ (Rk.map_add_ker f X))

theorem exists_finite {ι : Type} (X : ι → Submodule Kᵐᵒᵖ M) {r} (l : r < mass (⨆ i, X i)) : ∃ s : Finset ι, r < mass (⨆ i : s, X i) := by
  have m : Monotone fun s : Finset ι => ⨆ i ∈ s, X i := fun _ _ l => biSup_mono l
  have k := (Rk.self (⨆ i, X i)).trans_lt (ENNReal.ofReal_pos.2 (sub_pos.2 l))
  nth_rw 2 [iSup_eq_iSup_finset] at k
  rw [Rk.iSup_right (i := ∅) m.directed_le (Rk_finite _ _), iInf_lt_iff] at k
  exact k.imp fun s k => by rw [iSup_subtype]; linarith [ENNReal.toReal_lt_of_lt_ofReal k, mass_sub (iSup₂_le_iSup (· ∈ s) X)]

open scoped Classical in
def stack [Zero E] (Z : α → α → E) (o : α) (t : γ → E) : Option (γ × α) → γ × α → E
  | none, (g, b) => if b = o then t g else 0
  | some (h, a), (g, b) => if g = h then Z a b else 0

theorem len_stack [Zero E] (f : E → M →ₗ[Kᵐᵒᵖ] N) (z : f 0 = 0) (Z : α → α → E) (o : α) (t : γ → E) :
    len (blocks (f <| stack Z o t · ·)) - len (blocks (f <| stack Z o (0 : γ → E) · ·)) = mass (⨆ g, (solve (f <| Z · ·) o).map (f (t g))) := by
  classical
  let Φ : (γ × α → M) →ₗ[Kᵐᵒᵖ] N := ∑ g, f (t g) ∘ₗ .proj (g, o)
  have mem (t : γ → E) (v) : v ∈ (blocks (f <| stack Z o t · ·)).ker ↔ ∑ g, f (t g) (v (g, o)) = 0 ∧ ∀ g a, ∑ b, f (Z a b) (v (g, b)) = 0 := by
    have e (p : Prop) [Decidable p] (a x) : f (if p then a else 0) x = if p then f a x else 0 := by split <;> simp [z]
    simp [funext_iff, blocks_apply, Option.forall, Fintype.sum_prod_type, stack, e]
  have e (t : γ → E) := mass_map (blocks (f <| stack Z o t · ·)) ⊤
  have k := mass_map Φ (blocks (f <| stack Z o (0 : γ → E) · ·)).ker
  simp only [Submodule.map_top, top_inf_eq] at e
  rw [show _ ⊓ Φ.ker = (blocks (f <| stack Z o t · ·)).ker from SetLike.ext fun v => by rw [Submodule.mem_inf, mem, mem]; simp [Φ, z, and_comm],
    show Submodule.map Φ _ = ⨆ g, (solve (f <| Z · ·) o).map (f (t g)) from le_antisymm ?_ (iSup_le fun g => ?_)] at k
  · change mass _ - mass _ = _; linarith [e t, e 0]
  · rintro _ ⟨v, m, rfl⟩
    rw [LinearMap.sum_apply]; exact Submodule.sum_mem_iSup fun g => ⟨_, mem_solve.2 ⟨_, ((mem ..).1 m).2 g, rfl⟩, rfl⟩
  rintro _ ⟨_, m, rfl⟩
  obtain ⟨v, h, rfl⟩ := mem_solve.1 m
  exact ⟨fun p => if p.1 = g then v p.2 else 0, (mem ..).2 (by simp [z, apply_ite, h]), by simp [Φ, apply_ite]⟩

end

variable (K) in
structure Mirror [Zero E] (val : E → Ω) where
  (V W : ℕ → Type)
  [group : ∀ n, AddCommGroup (V n)]
  [module : ∀ n, Module Kᵐᵒᵖ (V n)]
  [finite : ∀ n, Module.Finite Kᵐᵒᵖ (V n)]
  [group' : ∀ n, AddCommGroup (W n)]
  [module' : ∀ n, Module Kᵐᵒᵖ (W n)]
  act (n : ℕ) : E → V n →ₗ[Kᵐᵒᵖ] W n
  zero : val 0 = 0 ∧ ∀ n, act n 0 = 0
  size : Tendsto (fun n : ℕ => mass (⊤ : Submodule Kᵐᵒᵖ (V n)) / n ^ 2) atTop (𝓝 1)
  ranks {α β : Type} [Fintype α] [Fintype β] (Z : α → β → E) : Tendsto (fun n : ℕ => len (blocks (act n <| Z · ·)) / n ^ 2) atTop (𝓝 (Mx.rk (.of (val <| Z · ·))))

attribute [instance] Mirror.group Mirror.module Mirror.finite Mirror.group' Mirror.module'

abbrev left (a : Ω) : Ω →ₗ[Ωᵐᵒᵖ] Ω := DistribSMul.toLinearMap _ _ a

namespace Mirror
variable [Zero E] {val : E → Ω} (A : Mirror K val) (Z : α → α → E) (o : α) {ι : Type} {u : E} (one : val u = 1)

include one

end FormsAsCovers.Summit.Prime.Yoneda.Mirror
