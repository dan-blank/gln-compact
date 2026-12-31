import Mathlib
import GaussianModel.FiniteCovers.Algebraicity.Flags.Main
open scoped FiniteCoverTheory.Flags

noncomputable section
namespace FiniteCoverTheory.Shtuka₂.Scaling
open FiniteCoverTheory.Flags Finset

variable {R Λ R' Λ' : Type*} [CompleteLattice R] [GaussianFoundations.RankLattice R] [CompleteSpace R] [CompleteLattice Λ] [GaussianFoundations.RankLattice Λ] [CompleteSpace Λ] [CompleteLattice R'] [GaussianFoundations.RankLattice R'] [CompleteSpace R'] [CompleteLattice Λ'] [GaussianFoundations.RankLattice Λ'] [CompleteSpace Λ'] {ι : Type*}

theorem gap_inf_inf (s : Finset ι) (f g : ι → R) : GaussianFoundations.exc (s.inf f) (s.inf g) ≤ ∑ i ∈ s, GaussianFoundations.exc (f i) (g i) := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons i s hi ih => rw [inf_cons, inf_cons, sum_cons]; linarith [GaussianFoundations.excess_inf_inf (f i) (s.inf f) (g i) (s.inf g)]

theorem gap_le_sum (s : Finset ι) (x : R) (g : ι → R) : GaussianFoundations.exc x (s.inf g) ≤ ∑ i ∈ s, GaussianFoundations.exc x (g i) :=
  (FiniteCoverTheory.Flags.excess_mono_left (Finset.le_inf fun _ _ => le_rfl) _).trans (gap_inf_inf s (fun _ => x) g)

theorem gap_eq_sum {s : Finset ι} {T : R} {k c : ι → R} (le : ∀ i ∈ s, k i ≤ c i) (le' : ∀ i ∈ s, c i ≤ T)
    (h : GaussianFoundations.exc T (s.inf k) = ∑ i ∈ s, GaussianFoundations.exc T (k i)) : GaussianFoundations.exc T (s.inf c) = ∑ i ∈ s, GaussianFoundations.exc T (c i) := by
  refine (gap_le_sum ..).antisymm ?_
  have e : ∑ i ∈ s, GaussianFoundations.exc (c i) (k i) = ∑ i ∈ s, GaussianFoundations.exc T (k i) - ∑ i ∈ s, GaussianFoundations.exc T (c i) := by
    rw [← sum_sub_distrib]
    refine sum_congr rfl fun i hi => ?_
    rw [GaussianFoundations.excess_of_ge₂ (le i hi), GaussianFoundations.excess_of_ge₂ (le' i hi), GaussianFoundations.excess_of_ge₂ ((le i hi).trans (le' i hi))]; ring
  linarith [GaussianFoundations.excess_triangle₄ T (s.inf c) (s.inf k), gap_inf_inf s c k]

variable (φ : BoundedLatticeHom Λ R)

def Indep (T : R) : Prop := ∀ X, GaussianFoundations.rk (T ⊓ φ X) = GaussianFoundations.rk T * GaussianFoundations.rk X

structure Slot (T k : R) : Prop where
  le : k ≤ T
  top : Indep φ T
  bot : Indep φ k

def cond (T k : R) (X : Λ) : R := k ⊔ T ⊓ φ X

variable {φ} {T k k' : R} {X Y : Λ}

theorem cond_mono (hk : k ≤ k') (h : X ≤ Y) : cond φ T k X ≤ cond φ T k' Y :=
  sup_le_sup hk (inf_le_inf_left _ (OrderHomClass.mono φ h))

theorem le_cond : k ≤ cond φ T k X := le_sup_left

namespace Slot
variable (h : Slot φ T k)
include h

theorem cond_le (X : Λ) : cond φ T k X ≤ T := sup_le h.le inf_le_left

theorem len_cond (X : Λ) : GaussianFoundations.rk (cond φ T k X) = GaussianFoundations.rk k + GaussianFoundations.exc T k * GaussianFoundations.rk X := by
  have := GaussianFoundations.rk_sup_add_inf k (T ⊓ φ X)
  rw [← inf_assoc, inf_of_le_left h.le, h.top, h.bot] at this
  rw [GaussianFoundations.excess_of_ge₂ h.le, cond]; linarith

theorem gap_top (X : Λ) : GaussianFoundations.exc T (cond φ T k X) = GaussianFoundations.exc T k * (1 - GaussianFoundations.rk X) := by
  rw [GaussianFoundations.excess_of_ge₂ (h.cond_le X), h.len_cond, GaussianFoundations.excess_of_ge₂ h.le]; ring

theorem cond_sup (X Y : Λ) : cond φ T k (X ⊔ Y) = cond φ T k X ⊔ cond φ T k Y := by
  have e : T ⊓ φ X ⊔ T ⊓ φ Y = T ⊓ φ (X ⊔ Y) := by
    refine GaussianFoundations.eq_of_le_of_rk_le (by rw [map_sup]; exact le_inf_sup) ?_
    have := GaussianFoundations.rk_sup_add_inf (T ⊓ φ X) (T ⊓ φ Y)
    rw [← inf_inf_distrib_left, ← map_inf, h.top, h.top, h.top] at this
    rw [h.top]; linear_combination GaussianFoundations.rk T * GaussianFoundations.rk_sup_add_inf X Y - this
  rw [cond, ← e, sup_sup_distrib_left]; rfl

theorem cond_inf (X Y : Λ) : cond φ T k (X ⊓ Y) = cond φ T k X ⊓ cond φ T k Y := by
  refine GaussianFoundations.eq_of_le_of_rk_le (le_inf (cond_mono le_rfl inf_le_left) (cond_mono le_rfl inf_le_right)) ?_
  have := GaussianFoundations.rk_sup_add_inf (cond φ T k X) (cond φ T k Y)
  rw [← h.cond_sup, h.len_cond, h.len_cond, h.len_cond] at this
  rw [h.len_cond]; linear_combination this - GaussianFoundations.exc T k * GaussianFoundations.rk_sup_add_inf X Y

theorem map_cond {φ' : BoundedLatticeHom Λ' R'} {f : GaussianFoundations.Flag.Map R R'} {g : GaussianFoundations.Flag.Map Λ Λ'} (hf : GaussianFoundations.Flag.Map.IsSpec f) (hg : GaussianFoundations.Flag.Map.IsSpec g)
    (e : ∀ X, f (φ X) = φ' (g X)) (h' : Slot φ' (f T) (f k)) (X : Λ) :
    f (cond φ T k X) = cond φ' (f T) (f k) (g X) := by
  refine (GaussianFoundations.eq_of_le_of_rk_le (sup_le (f.mono le_sup_left) ?_) ?_).symm
  · have : f (T ⊓ φ X) = f T ⊓ φ' (g X) :=
      GaussianFoundations.eq_of_le_of_rk_le (e X ▸ f.inf_le _ _) (by rw [h'.top, hf.rk_eq, hf.rk_eq, hg.rk_eq, h.top])
    exact this ▸ f.mono le_sup_right
  · change GaussianFoundations.rk (f (cond φ T k X)) ≤ GaussianFoundations.rk (cond φ' (f T) (f k) (g X))
    rw [hf.rk_eq, h.len_cond, h'.len_cond, GaussianFoundations.excess_of_ge₂ h.le, GaussianFoundations.excess_of_ge₂ h'.le]
    simp [hf.rk_eq, hg.rk_eq]

end Slot

variable {L : Type} [CompleteLattice L] [GaussianFoundations.RankLattice L] [CompleteSpace L] {Z : GaussianFoundations.Flag L} {x y : ℝ}

def tail (Z : GaussianFoundations.Flag L) (u : ℝ) : ℝ := 1 - GaussianFoundations.rk (Z (-u))

def prim (Z : GaussianFoundations.Flag L) (x : ℝ) : ℝ := ∫ u in 0..x, tail Z u

@[simp] theorem prim_zero (Z : GaussianFoundations.Flag L) : prim Z 0 = 0 := by simp [prim]

end FiniteCoverTheory.Shtuka₂.Scaling
