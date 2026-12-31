import GaussianModel.SteinbergRankThree.Frames.Forms.Wronskians.Monomials
import GaussianModel.SteinbergRankThree.Lamination.Diagonals.TaylorIdentities
import GaussianModel.SteinbergRankThree.Frames.Forms.Wronskians.LocalGeneration

noncomputable section

namespace SteinbergRankThree.Lam.Wronskian
open GaussianFoundations Maass RankTwoForms Half Filter MeasureTheory Function Submodule

variable [Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {t q h : ℝ}

theorem le_realDim_of_generates_jets {P H κ : Type} [Leaf P] [TopologicalSpace H] [MeasureSpace H] [Fintype κ] {L : Cuts K P H} {Z : κ → Set H} {A : κ → _} {r : κ → ℝ}
    {D s e} {B : L.Sub} (p : 0 ≤ h) (m : ∀ k, MeasurableSet (Z k)) (d : Pairwise (Disjoint on Z)) (a : ∀ k, IsProjection (A k) (r k)) (o : IsOper D)
    (l : ∀ k, RankLe (fun i f => A k i (D i f)) (h * r k)) (f : ∀ u, ∃ c : (Bop K)ᵐᵒᵖ, ∀ k, c • L.only (Z k) (L.app (A k) (s + L.app D e)) = L.only (Z k) (L.app (A k) u))
    (b : ∀ k, ∀ u ∈ B, L.only (Z k) (L.app (A k) u) = 0) :
    (1 - h) * ∑ k, L.unit * volume.real (Z k ∩ L.window) * r k ≤ realModuleDim₂ ((span _ {s}).map B.mkQ) := by
  classical
  let Φ := ∑ k, L.only (Z k) * L.app (A k)
  have c : ⨆ k, LinearMap.range (L.only (Z k) * L.app (A k)) ≤ (span _ {s}).map Φ ⊔ ⨆ k, LinearMap.range (L.only (Z k) * L.app fun i f => A k i (D i f)) := by
    refine iSup_le fun k => ?_
    rintro _ ⟨u, rfl⟩
    obtain ⟨c, f⟩ := f (L.only (Z k) u)
    convert add_mem_sup (mem_map_of_mem (f := Φ) (smul_mem _ c (mem_span_singleton_self s))) 
      (sum_mem_iSup fun k => LinearMap.mem_range_self (L.only (Z k) * L.app fun i f => A k i (D i f)) (c • e)) using 1
    simp only [map_add, smul_add] at f
    simp only [Φ, LinearMap.sum_apply, L.app_comp (a _).isOper o, Module.End.mul_apply, map_smul, Finset.smul_sum, ← Finset.sum_add_distrib, f]
    rw [Fintype.sum_eq_single k fun j n => ?_]
    · rw [← L.only_app _ (a k).isOper, L.only_only (m k) (m k), Set.inter_self]
    · rw [← L.only_app _ (a j).isOper, L.only_only (m j) (m k), (d n).inter_eq, L.only_empty]; rfl
  have F : dim (span (Bop K)ᵐᵒᵖ {s}) ≠ ⊤ := dim_ne_top_of_fg (fg_span_singleton s)
  have n (k) (_ : k ∈ Finset.univ) : 0 ≤ L.unit * volume.real (Z k ∩ L.window) * (h * r k) := by have := (a k).nonneg; have := L.unit_pos; positivity
  replace c := dim_mono c
  grw [L.dim_iSup_range m d a, dim_sup_le, dim_iSup_le, Finset.sum_le_sum fun k _ => L.dim_range_le (m k) ((a k).isOper.comp o) (l k),
    dim_map_le_dim_map (g := B.mkQ) (f := Φ) fun u _ z => by simp [Φ, b _ u (by simpa using z)],
    ← ENNReal.ofReal_sum_of_nonneg n, ← ENNReal.ofReal_toReal (dim_map_ne_top F _), ← ENNReal.ofReal_add ENNReal.toReal_nonneg (Finset.sum_nonneg n),
    ENNReal.ofReal_le_ofReal_iff (add_nonneg ENNReal.toReal_nonneg (Finset.sum_nonneg n))] at c
  simpa [sub_mul, realModuleDim₂, Finset.mul_sum, mul_left_comm h] using c

variable {J : Type} [Fintype J] [DecidableEq J] {L : Cuts K (Option J → Hs) (Option J → G)} {s e : L.Fun} {Z : Option J → Set G}

end SteinbergRankThree.Lam.Wronskian
