import GaussianModel.FormsAsCovers.MainTheorem.FarBound.Wild.Flanders.CompleteSpaces
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic

noncomputable section

namespace FormsAsCovers.Summit.Far.Double

open Finset Filter Topology
open scoped ENNReal NNReal

variable {Λ M N : Type} [Ring Λ] [AddCommGroup M] [Module Λ M] [AddCommGroup N] [Module Λ N] (G : QuaternionForms.Gauge Λ) {D : Type*}

theorem le_of_forall_nat {x S : ℝ≥0∞} (h : ∀ k : ℕ, k * x ≤ (k + 1) * S) : x ≤ S := by
  induction S using ENNReal.recTopCoe with | top => exact le_top | coe S => ?_
  lift x to ℝ≥0 using ne_top_of_le_ne_top (b := (1 + 1) * S) (by finiteness) (by simpa using h 1)
  by_contra! l
  obtain ⟨k, big⟩ := exists_nat_gt ((S : ℝ) / (x - S))
  have : (k : ℝ) * x ≤ (k + 1) * S := mod_cast h k
  linarith [(div_lt_iff₀ (sub_pos.2 (show (S : ℝ) < x from mod_cast l))).1 big]

variable [Algebra ℚ Λ]

theorem pencil_le (u v : M →ₗ[Λ] N) (X : Submodule Λ M) (Y) (k : ℕ) : k * G (X.map u) Y ≤ ∑ n : Fin (k + 1), G (X.map (n.1 • u + v)) Y := by
  let : Module ℚ N := .compHom N (algebraMap ℚ Λ)
  have : IsScalarTower ℚ Λ N := .of_algebraMap_smul fun _ _ => rfl
  obtain ⟨W, inv⟩ : ∃ W, W * Matrix.vandermonde (fun n : Fin (k + 1) => (n.1 : ℚ)) = 1 :=
    ⟨_, Matrix.nonsing_inv_mul _ (Matrix.det_vandermonde_ne_zero_iff.2 (Nat.cast_injective.comp Fin.val_injective)).isUnit⟩
  have dual {j} (a : j ≤ k) : ∃ l : (Fin (k + 1) → N) →ₗ[Λ] N, ∀ i ≤ k, ∀ w, l (fun n => n.1 ^ i • w) = if j = i then w else 0 :=
    ⟨∑ n, W ⟨j, by omega⟩ n • .proj n, fun i b w => by
      have := congrArg (· • w) (congrFun₂ inv ⟨j, by omega⟩ ⟨i, by omega⟩)
      rw [Matrix.one_apply, if_congr Fin.mk_eq_mk rfl rfl] at this
      simpa [Matrix.mul_apply, sum_smul, mul_smul, ← Nat.cast_smul_eq_nsmul ℚ] using this⟩
  let p (i : ℕ) : M →ₗ[Λ] Fin (k + 1) → N := .pi fun n => n.1 ^ i • (n.1 • u + v)
  have eq i x : p i x = (fun n : Fin (k + 1) => n.1 ^ (i + 1) • u x) + fun n => n.1 ^ i • v x := by ext n; simp [p, pow_succ, mul_smul]
  have key j (a : j ≤ k) : j * G (X.map u) Y ≤ G ((range j).sup fun i => X.map (p i)) (.pi .univ fun _ => Y) := by
    induction j with
    | zero => simp
    | succ j ih =>
      obtain ⟨l, e⟩ := dual a
      rw [range_add_one, sup_insert, sup_comm, G.sup_left, Nat.cast_succ, add_one_mul]
      refine add_le_add (ih (by omega)) (le_trans ?_ (G.anti_right (Y := Y.comap l) (sup_le (Finset.sup_le fun i m => ?_) fun w m => ?_)))
      · rw [← G.map_left, ← Submodule.map_comp, show l ∘ₗ p j = u by ext x; simp [eq, e _ a, e j (by omega)]]
      · rintro _ ⟨x, -, rfl⟩
        have := mem_range.1 m
        simp [eq, e i (by omega), e (i + 1) (by omega), this.ne', show j + 1 ≠ i by omega]
      have sum : w = ∑ i : Fin (k + 1), fun n : Fin (k + 1) => n.1 ^ i.1 • ∑ t, W i t • w t := funext fun n => by
        have := congr(∑ t, $(mul_eq_one_comm.1 inv) n t • w t)
        simp only [Matrix.mul_apply, sum_smul] at this
        rw [sum_comm] at this
        simpa [Matrix.one_apply, smul_sum, mul_smul, ← Nat.cast_smul_eq_nsmul ℚ] using this.symm
      rw [Submodule.mem_comap, sum, map_sum]
      refine sum_mem fun i _ => ?_
      rw [e _ i.is_le]; split
      exacts [sum_mem fun t _ => Y.smul_of_tower_mem _ (m t trivial), zero_mem _]
  refine (key k le_rfl).trans ((G.mono_left (Finset.sup_le fun i _ => ?_)).trans_eq (G.pi ..))
  rintro _ ⟨x, m, rfl⟩ n -
  exact nsmul_mem (Submodule.mem_map_of_mem m) _

theorem le_sum_gauge_map_smul_add_for_leak (u v : M →ₗ[Λ] N) (X : Submodule Λ M) (Y : Submodule Λ N) (k : ℕ) :
    k * (G (X.map u) Y + G ((X ⊓ Y.comap u).map v) (X.map u ⊔ Y)) ≤ ∑ n : Fin (k + 1), G (X.map (n.1 • u + v)) Y := by
  rw [← G.sup_left, sup_comm, G.sup_left, mul_add]
  grw [pencil_le G u v, show (k : ℝ≥0∞) * G ((X ⊓ Y.comap u).map v) Y ≤ ∑ _ : Fin (k + 1), G ((X ⊓ Y.comap u).map v) Y by simp [add_mul], ← sum_add_distrib]
  refine sum_le_sum fun n _ => ?_
  rw [← G.sup_left, ← G.sup_self (X.map _)]
  refine G.mono_left (sup_le ?_ le_sup_left)
  rintro _ ⟨x, m, rfl⟩
  exact Submodule.mem_sup.2 ⟨_, ⟨x, m.1, rfl⟩, _, neg_mem (nsmul_mem (show u x ∈ Y from m.2) n.1), by simp⟩

theorem exists_general (𝒞 : AddSubmonoid (M →ₗ[Λ] N)) {X : D → Submodule Λ M} (Y : D → Submodule Λ N) {s : Finset D} (fin : ∀ a ∈ s, G (X a) ⊥ ≠ ∞) {τ : ℝ≥0∞}
    (pos : τ ≠ 0) : ∃ c ∈ 𝒞, ∀ c' ∈ 𝒞, ∀ a ∈ s, G ((X a ⊓ (Y a).comap c).map c') ((X a).map c ⊔ Y a) ≤ τ := by
  obtain ⟨Φ, eq⟩ : ∃ Φ : 𝒞 → ℝ≥0∞, ∀ c, Φ c = ∑ a ∈ s, G ((X a).map c.1) (Y a) := ⟨_, fun _ => rfl⟩
  have top : ⨆ c, Φ c ≠ ∞ := ne_top_of_le_ne_top (ENNReal.sum_ne_top.2 fin) (iSup_le fun c => by
    rw [eq]; exact sum_le_sum fun a _ => by rw [G.map_left]; exact G.anti_right bot_le)
  obtain ⟨c, near⟩ : ∃ c, ⨆ c, Φ c < Φ c + τ := lt_iSup_iff.1 ((ENNReal.lt_add_right top pos).trans_eq (ENNReal.iSup_add Φ))
  refine ⟨c, c.2, fun c' m a o => ENNReal.le_of_add_le_add_left (ne_top_of_le_ne_top top (le_iSup Φ c)) (le_trans (le_of_forall_nat fun k => ?_) near.le)⟩
  have one := single_le_sum (f := fun a => G ((X a ⊓ (Y a).comap c.1).map c') ((X a).map c.1 ⊔ Y a)) (fun _ _ => bot_le) o
  have two := sum_le_sum (s := s) fun a _ => le_sum_gauge_map_smul_add_for_leak G c.1 c' (X a) (Y a) k
  have three := sum_le_sum (s := univ) fun (n : Fin (k + 1)) _ => (eq ⟨n.1 • c.1 + c', add_mem (nsmul_mem c.2 _) m⟩).ge.trans (le_iSup Φ _)
  rw [← mul_sum, sum_add_distrib, ← eq, sum_comm] at two
  exact (mul_le_mul_right (add_le_add le_rfl one) _).trans (two.trans (three.trans_eq (by simp)))

end FormsAsCovers.Summit.Far.Double
