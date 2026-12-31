import GaussianModel.SteinbergRankThree.Picard.Modules.Flat.Algebra.GeneralSections
import GaussianModel.SteinbergRankThree.Picard.Modules.Flat.Algebra.QuotientAnnihilation

namespace SteinbergRankThree.Picard.Modules.Flat

open GaussianFoundations Maass Filter Finset

variable {Ω : Lin} {h l J : ℕ} {o : ℕ → Ops Ω h l J} {b c : Fin J} {k k₀ : Fin J → ℕ} {W : Elements Ω J} {w f y : Finset (Fin h) → UltrafilterGermRing Ω}

theorem kosMatrix_mem (le : k ≤ 1) (I I') : kosMatrix (own o) I I' ∈ words o c (#I', k) (#I, k) := sum_mem fun j i => ite_mem.2 ⟨by
  rintro rfl
  exact zsmul_mem (card_erase_add_one i ▸ ⟨_, fun _ _ => .own j ((card_erase_lt_of_mem i).trans_le (card_finset_fin_le I)) le, rfl⟩) _, by simp⟩

theorem mul_mem_words {e e' e'' x y} : x ∈ words o c e' e'' → y ∈ words o c e e' → x * y ∈ words o c e e''
  | ⟨x, m, p⟩, ⟨y, m', q⟩ => ⟨x * y, fun n i => .mul (m n i) (m' n i), p ▸ q ▸ rfl⟩

theorem IsNet.comb_kos {T B s} (n : IsNet (own o) T B) (t : ∀ I, y I ∈ T #I) (z : ∀ I, kos (own o) f I ∈ B #I)
    (e : ∀ I, f I - kos (own o) y I - comb o b s 0 * w I ∈ B #I) (I) : comb o b s 0 * kos (own o) w I ∈ B #I := by
  simpa [n.kos_kos t, kos_mul (T := ⊤) (x := fun _ => _) (fun a i y _ => (commute_own_comb o a i b s 0).left_comm y) fun _ => trivial] using
    sub_mem (z I) (kos_mem (f := f - kos (own o) y - fun I => comb o b s 0 * w I) n.bot e I)

theorem Obeys.exchange {M s} (r : Obeys o c M W k₀) (reg : ∀ m, (M m).Regular o k₀) (inj : ∀ m, (M m).Injective h k₀ b (comb o b s))
    (lo : k₀ ≤ k) (hi : k ≤ 1) (kb : k b = 0) (kc : k c = 0) (ne : b ≠ c) (s') (t : ∀ I, w I ∈ W.T (#I, k))
    (z : ∀ I, comb o b s 0 * kos (own o) w I ∈ W.B (#I, k + Pi.single b 1)) :
    ∃ y, (∀ I, y I ∈ W.T (#I, k + Pi.single c 1)) ∧ ∀ I, comb o c s' 0 * w I - kos (own o) y I ∈ W.B (#I, k + Pi.single c 1) := by
  have f (I : Finset (Fin h)) : Deg.Fit h c k₀ (#I, k) := ⟨⟨card_finset_fin_le I, hi, kc⟩, lo⟩
  have f' (I : Finset (Fin h)) : Deg.Fit h c (k₀ + Pi.single b 1) (#I, k + Pi.single b 1) :=
    ⟨⟨card_finset_fin_le I, fun i => by have := hi i; by_cases i = b <;> simp_all, by simp [kc, ne]⟩, by simpa⟩
  have := r.kills (g := fun I I' => comb o b s 0 * kosMatrix (own o) I I') (p := kosMatrix (own o)) s' f (f' · |>.base) f
  simp only [Elements.Solves, mul_assoc, ← mul_sum, sum_kosMatrix, one_mul] at this
  exact this (fun m x t z => ((reg m).own lo).2 x t fun I => inj m _ (f I).auxiliary_le k lo _ (kos_mem ((reg m).own lo).1.top t I) (kb ▸ z I))
    (fun I I' => mul_mem_words (by simpa [Deg.down] using (f' I).comb_mem (o := o) s) (kosMatrix_mem hi I I')) (kosMatrix_mem hi) w t z

variable [Tensor Ω] [Complete Ω] [IsRich Ω] [IsAddTorsionFree Ω.M]

end SteinbergRankThree.Picard.Modules.Flat
