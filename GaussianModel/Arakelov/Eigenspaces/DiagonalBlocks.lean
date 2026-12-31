import GaussianModel.Arakelov.Eigenspaces.ScalarPowers
import GaussianModel.Arakelov.Transfer.SplitProducts

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Arakelov.Eigen
open GaussianCohomology Matrix Filter Topology GaussianVarieties Setting Ground
open RankTwoForms.Planes (Adm)
open Arakelov.Transfer (Ruler Fibre Germ Spare toeplitz toeplitz_mul toeplitz_one branch spread tame mild rational widen jet jets)
open GaussianVarieties.Transfer (cube)
open Fintype (card)
variable {J σ ν : Type} [Fintype J] [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν] {K w : ℕ} (𝔣 : Fibre Qbar σ ν) (M N : Matrix ν ν (MvPowerSeries σ Qbar))

theorem toeplitz_apply (p q) : toeplitz w M p q = if p.2 ≤ q.2 then (M p.1 q.1).coeff (cube w q.2 - cube w p.2) else 0 :=
  (MvPowerSeries.coeff_monomial_mul ..).trans (if_congr .rfl (one_mul _) rfl)

def cellOf (K : ℕ) (p : ν × (σ → Fin w)) (j : σ) : ℕ := K * p.2 j / w
def blocks (K w : ℕ) := of fun p q => if cellOf K p = cellOf K q then toeplitz w M p q else 0

theorem toeplitz_eq_zero (K) (p q) : toeplitz w M p q = 0 ∨ cellOf K p ≤ cellOf K q := by
  rw [toeplitz_apply]; split_ifs with h; exacts [.inr fun j => by unfold cellOf; gcongr; exact h j, .inl rfl]

theorem blocks_mul : blocks M K w * blocks N K w = blocks (M * N) K w := by
  ext p q; simp only [blocks, ← toeplitz_mul, mul_apply, of_apply, Finset.ite_sum_zero]
  refine Finset.sum_congr rfl fun r _ => ?_
  have := toeplitz_eq_zero M K p r; have := toeplitz_eq_zero N K r q; have := le_antisymm (a := cellOf K p) (b := cellOf K r); grind

theorem blocks_one : blocks (1 : Matrix ν ν (MvPowerSeries σ Qbar)) K w = 1 := by ext; simp +contextual [blocks, toeplitz_one, one_apply]; grind

def below (K w : ℕ) (j : σ) (t : ℕ) := diagonal fun p : ν × (σ → Fin w) => if cellOf K p j < t then (1 : Qbar) else 0

theorem below_mul (j t) : below K w j t * (toeplitz w M * below K w j t) = toeplitz w M * below K w j t := by
  ext p q; have := (toeplitz_eq_zero M K p q).imp_right (· j); simp only [below, diagonal_mul, mul_diagonal]; grind

theorem cellOf_lt (pos : 0 < K) (p : ν × (σ → Fin w)) (j t) : cellOf K p j < t ↔ p.2 j < ⌈(t / K * w : ℝ)⌉₊ := by
  rw [cellOf, Nat.div_lt_iff_lt_mul (p.2 j).pos, Nat.lt_ceil, div_mul_eq_mul_div, lt_div_iff₀' (by positivity)]; norm_cast

def basis (z : Germ Qbar σ ν) : Matrix ν ν (MvPowerSeries σ Qbar) := 𝔣.vandermonde.submatrix (Fintype.equivFin ν) id * diagonal (branch · z)

theorem basis_mul (y z : Germ Qbar σ ν) : basis 𝔣 y * diagonal (branch · z) = basis 𝔣 (y * z) := by simp [basis, Matrix.mul_assoc]

theorem im_basis (z) {b : σ → ℕ} (le : ∀ j, b j ≤ w) : im (diagonal (fun p : ν × (σ → Fin w) => if ∀ j, p.2 j < b j then (1 : Qbar) else 0) * toeplitz w (basis 𝔣 z)) =
    ((𝔣.cell b).map (.mulRight _ z)).map (jet w) := by
  have row (p) : (diagonal (fun p : ν × (σ → Fin w) => if ∀ j, p.2 j < b j then (1 : Qbar) else 0) * toeplitz w (basis 𝔣 z)).row p =
      if ∀ j, p.2 j < b j then jet w (𝔣.frame (Pi.single (Fintype.equivFin ν p.1) (.monomial (cube w p.2) 1)) * z) else 0 := by
    ext q; rw [row_apply, diagonal_mul]; split_ifs <;> simp [toeplitz, basis, Transfer.jet_eq, Fibre.frame_monomial, Fibre.vandermonde, mul_assoc,
      show ∀ (v : ν) m, branch v (.monomial m 1 : Germ Qbar σ ν) = _ from fun _ _ => MvPowerSeries.map_monomial ..]
  rw [im, range_vecMulLinear, Fibre.cell, ← Submodule.map_comp, ← Submodule.map_comp, ← Submodule.iSup_map_single]
  refine le_antisymm (Submodule.span_le.2 (Set.range_subset_iff.2 fun p => ?_)) (Submodule.map_le_iff_le_comap.2 (iSup_le fun j =>
    Submodule.map_le_iff_le_comap.2 (GaussianVarieties.Transfer.box_le fun m l => ?_)))
  · rw [row]; split_ifs with h
    exacts [⟨_, Submodule.mem_iSup_of_mem _ ⟨_, GaussianVarieties.Transfer.monomial_mem_box (m := cube w p.2) 1 h, rfl⟩, rfl⟩, zero_mem _]
  obtain ⟨p, rfl⟩ := Transfer.exists_cube fun j => (l j).trans_le (le j)
  rw [Submodule.mem_comap, Submodule.mem_comap]
  exact Submodule.subset_span ⟨((Fintype.equivFin ν).symm j, p), by rw [row]; simp [show ∀ j, p j < b j from l]⟩

variable [Ground] [Plain] {S : Set GaussianFoundations.Site} {ε : ℝ} {U : Ruler} {𝔖 : Scene J (Spare ⊕ σ) U} (𝒟 : 𝔖.Descent ν S) {g : Germ Qbar σ ν}

def wide : Mats σ ν U →+* Mats (Spare ⊕ σ) ν U := .mk' ⟨⟨fun A u => spread (A u), funext fun _ => by simp [spread]⟩, fun _ _ => funext fun _ => (Transfer.spread_mul ..).symm⟩
  fun _ _ => funext fun _ => by simp [spread, kronecker_add, submatrix_add]

theorem wide_apply (A : Mats σ ν U) (u) : wide A u = spread (A u) := rfl
theorem wide_mem {A : Mats σ ν U} (h : ∀ j, Entries Adm fun i => A (𝔖.link j i)) : wide A ∈ 𝔖.adm ν := fun j => ((Entries.one (Adm.const 1)).kronecker (h j) Adm.mul).submatrix _ _

variable (𝔖) in
theorem toeplitz_mem {M : Matrix ν ν _} (h : ∀ a b, M a b ∈ tame Qbar σ) : wide (fun _ => toeplitz _ M) ∈ 𝔖.adm ν :=
  wide_mem fun j => Transfer.adm_toeplitz (𝔖.link j).short fun _ _ => Transfer.const_mem_mild (h ..)

variable (𝔖) in
theorem power_mem (h : g ∈ tame _ σ) (k : ℕ) : wide (fun u => toeplitz _ (diagonal (branch · (g ^ (U.w u / k))))) ∈ 𝔖.adm ν :=
  wide_mem fun j => Transfer.adm_toeplitz (𝔖.link j).short fun a b => by
    simp only [diagonal_apply]; split_ifs
    exacts [Transfer.branch_mem_mild _ (Transfer.pow_mem_mild h ((𝔖.link j).short.mono (.of_forall fun _ => Nat.div_le_self ..))), Transfer.const_mem_mild (zero_mem _)]

end Arakelov.Eigen
