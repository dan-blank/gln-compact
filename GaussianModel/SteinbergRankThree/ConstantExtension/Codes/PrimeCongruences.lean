import GaussianModel.SteinbergRankThree.ConstantExtension.Statement

noncomputable section
namespace SteinbergRankThree.Constants
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Integers GaussianFoundations.Probe Filter NumberField Module
open GaussianFoundations.Ideles (Place pnorm)
open Maass.Legs (Factors primesAbove mem_primesAbove exists_pnorm_eq_pow logb_pnorm_mem eventually_primesAbove)

variable {L L' : Lin} [World L] [World L'] {M : SubField L} {j : PartialFieldEmb M L'} {F : Type} [Field F] [NumberField F]

namespace Carries
variable {U V : L.Div} {V' : L'.Div}

theorem sum {α : Type} {s : Finset α} {V : α → L.Div} {V' : α → L'.Div} (h : ∀ a ∈ s, Carries j (V a) (V' a)) (p : ∀ a ∈ s, 0 ≤ V a ∧ 0 ≤ V' a)
    (d : (s : Set α).Pairwise fun a b => V a ⊓ V b = 0 ∧ V' a ⊓ V' b = 0) : Carries j (∑ a ∈ s, V a) (∑ a ∈ s, V' a) := fun X Y x y a b t q => by
  have r : 0 ≤ 2 * t := by positivity
  rw [Finset.smul_sum, Finset.smul_sum, lenDist, lenDist,
    mul_distAt_sum _ _ (fun a m => smul_nonneg r (p a m).1) (d.imp fun _ _ k => smul_inf_smul r r k.1),
    mul_distAt_sum _ _ (fun a m => smul_nonneg q.le (p a m).2) (d.imp fun _ _ k => smul_inf_smul q.le q.le k.2)]
  exact Finset.sum_le_sum fun i m => h i m x y a b t q

theorem congr (h : Carries j V V') (u : 0 ≤ U) (v : 0 ≤ V) (null : ddeg |U - V| = 0) : Carries j U V' := fun X Y x y a b t q => by
  have r : 0 ≤ 2 * t := by positivity
  have e : ddeg ((2 * t) • U) = ddeg ((2 * t) • (U + |U - V|)) := by simp [null]
  refine (h x y a b t q).trans ?_
  rw [lenDist, lenDist, distAt_congr (smul_nonneg r u) (smul_le_smul_of_nonneg_left (le_add_of_nonneg_right (abs_nonneg _)) r) e, e]
  exact mul_distAt_mono (smul_nonneg r v) (smul_le_smul_of_nonneg_left (sub_le_iff_le_add'.1 (abs_sub_comm U V ▸ le_abs_self _)) r) X Y

theorem distAt_le (h : Carries j V V') (d : ddeg V = 1) (d' : ddeg V' = 1) {X Y : L.Sub Unit} (x : M X) (y : M Y) (a : Bdl X) (b : Bdl Y) {t : ℝ} (p : 0 < t) :
    distAt (t • V') (j X) (j Y) ≤ 2 * distAt ((2 * t) • V) X Y := le_of_mul_le_mul_left (by
  have := h x y a b t p
  simp only [lenDist, map_smul, d, d', smul_eq_mul] at this; linarith) p

end Carries

end SteinbergRankThree.Constants
