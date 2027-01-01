import GaussianModel.FormsAsCovers.ShtukaSquare.Towers.Uniqueness
import GaussianModel.FormsAsCovers.HallTheorem.RankRings

noncomputable section
namespace FormsAsCovers.Blur.True
open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Set Function Filter Topology Grand Grand.Variety MulOpposite
open Submodule (span subset_span span_le)
open scoped Pointwise ENNReal

variable {K F ι : Type} [OpField K] [OpField F] [Consts K F] {E : Fin 2 → Fin 2 → F} {V J : Submodule Kᵐᵒᵖ F} {u : ι → F} {m : F} {η ε : ℝ}

def reach (u : ι → F) (V : Submodule Kᵐᵒᵖ F) : Submodule Kᵐᵒᵖ F := ⨆ j, V.map (lmul K (u j))

theorem mul_mem_reach {ξ} (h : ξ ∈ V) (u : ι → F) (j) : u j * ξ ∈ reach u V := Submodule.mem_iSup_of_mem j ⟨ξ, h, rfl⟩

theorem Rk_triangular [DecidableEq ι] {u' U : ι → F} (h : Hall.IsUnits E) (v : ∀ i j, ∀ ξ ∈ V, E i j * ξ ∈ V) (kept : ∀ i j, ∀ ξ ∈ J, E i j * ξ ∈ J)
    (cu : ∀ l i j, Commute (u l) (E i j)) (cu' : ∀ l i j, Commute (u' l) (E i j)) (cm : ∀ i j, Commute m (E i j)) (l : ι) {S : Set ι} (out : l ∉ S)
    (eq : ∀ j, U j = u' j * E 0 0 + u j * E 1 1 + if j = l then m * E 0 1 else 0) :
    Rk (reach u V) J + Rk (reach u' V ⊔ (V ⊓ ((⨆ j ∈ S, V.map (lmul K (u j))) ⊔ J).comap (lmul K (u l))).map (lmul K m)) J ≤ 2 * Rk (reach U V) J := by
  have half {X X' : Submodule Kᵐᵒᵖ F} (i) (l : ∀ k, X ≤ X'.comap (lmul K (E i k))) : Rk X J ≤ 2 * Rk X' J := by
    have : X ≤ reach (E · i) X' := fun ξ m => by
      rw [← one_mul ξ, ← h.sum, Finset.sum_mul]; exact sum_mem fun k _ => by simpa [h.mul'] using mul_mem_reach (V := X') (ξ := E i k * ξ) (l k m) (E · i) k
    have each (k) : Rk (X'.map (lmul K (E k i))) J ≤ Rk X' J := by rw [Rk.map_left]; exact Rk.anti_right fun ξ => kept k i ξ
    grw [Rk.mono_left this, reach, Rk.iSup_le_sum, Fin.sum_univ_two, each, each, two_mul]
  generalize e : reach U V ⊔ J = W
  have mem (j : ι) (i k : Fin 2) {ξ : F} (x : ξ ∈ V) : U j * (E i k * ξ) ∈ W := by rw [← e]; exact Submodule.mem_sup_left (mul_mem_reach (v i k ξ x) U j)
  have top (j : ι) (k : Fin 2) {ξ : F} (x : ξ ∈ V) : E 0 k * (u' j * ξ) ∈ W := by
    rw [← (cu' j 0 k).left_comm]; simpa [eq, add_mul, mul_assoc, h.mul'] using mem j 0 k x
  have low (j : ι) (k : Fin 2) {ξ : F} (x : ξ ∈ V) : E 1 k * (u j * ξ) + (if j = l then E 0 k * (m * ξ) else 0) ∈ W := by
    rw [← (cu j 1 k).left_comm, ← (cm 0 k).left_comm]; simpa [eq, add_mul, mul_assoc, h.mul'] using mem j 1 k x
  have le : J ≤ W := e ▸ le_sup_right
  conv_rhs => rw [← Rk.sup_self, e]
  rw [← Rk.map_add_comap (f := lmul K (E 1 1)) (Y := J) (Y' := J) (kept 1 1) W, mul_add]
  refine add_le_add (half 1 fun k => iSup_le fun j => Submodule.map_le_iff_le_comap.2 fun ξ x => ?_) (half 0 fun k ξ x => ?_)
  · simp only [Submodule.mem_comap, Submodule.mem_map, lmul_apply]; exact ⟨_, low j k x, by simp [mul_add, h.mul']⟩
  refine Submodule.mem_inf.2 ⟨?_, by simp [h.mul']⟩
  refine sup_le (c := W.comap (lmul K (E 0 k))) (iSup_le fun j => Submodule.map_le_iff_le_comap.2 fun ξ x => by simpa using top j k x)
    (Submodule.map_le_iff_le_comap.2 fun ξ x => ?_) x
  have := sup_le (c := W.comap (lmul K (E 1 k))) (iSup₂_le fun j (s : j ∈ S) => Submodule.map_le_iff_le_comap.2 fun ξ x => by
    simpa [ne_of_mem_of_not_mem s out] using low j k x) (fun _ x => le (kept 1 k _ x)) x.2
  simpa using sub_mem (low l k x.1) this

theorem exists_column {N : ℕ} (f : Fin (N + 1) → Submodule Kᵐᵒᵖ F) (J) : ∃ l, (N + 1) * Rk (f l) ((⨆ j ∈ Iio l, f j) ⊔ J) ≤ Rk (⨆ j, f j) J := by
  obtain ⟨l, min⟩ := Finite.exists_min fun l => Rk (f l) ((⨆ j ∈ Iio l, f j) ⊔ J)
  have this (k : ℕ) (le : k ≤ N + 1) : k * Rk (f l) ((⨆ j ∈ Iio l, f j) ⊔ J) ≤ Rk (⨆ (j : Fin (N + 1)) (_ : j.1 < k), f j) J := by
    induction k with
    | zero => simp
    | succ k i =>
      rw [Nat.cast_succ, add_one_mul]
      exact (add_le_add (i (by omega)) (min ⟨k, le⟩)).trans ((Rk.sup_left ..).ge.trans (Rk.mono_left (sup_le (biSup_mono fun _ => Nat.lt_succ_of_lt)
        (le_iSup₂_of_le ⟨k, le⟩ k.lt_succ_self le_rfl))))
  exact ⟨l, le_trans (by simp) ((this _ le_rfl).trans (Rk.mono_left (iSup₂_le_iSup ..)))⟩

variable [Serves K F]

end FormsAsCovers.Blur.True
