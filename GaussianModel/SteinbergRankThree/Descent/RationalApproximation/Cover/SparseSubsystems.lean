import GaussianModel.SteinbergRankThree.Descent.RationalApproximation.Defs
import GaussianModel.Foundations.Nullstellensatz.Shadow.Defs

namespace SteinbergRankThree.Descent
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Nullstellensatz Maass Maass.Hulls Lin.Sub Filter

variable {Ω Ω' : Lin} [Tensor Ω] [Tensor Ω'] (j : SitedFieldEmbedding Ω Ω') {k : SubField Ω} {N : Ω'.Sub Unit} {R A J : Ω.Sub Unit}
  {B : GaussianFoundations.Flag (Ω.Sub Unit)} {s ε Λ : ℝ}

theorem Sparse.mul [Complete Ω] {N P Q : Ω.Sub Unit} {S : Set Site} (h : Sparse k N A s ε) (s0 : 0 ≤ s) (r : k.Rich) (kp : k P) (kq : k Q)
    (cs : S.Countable) (n : On S N) (a : On S A) (p : On Sᶜ P) (q : On Sᶜ Q) : Sparse k (N ⊓ P) (A ⊔ Q) s (ε * exc P Q) := by
  intro Y y le
  rw [excess_inf_sup_of_on_compl₂ n a p q]
  by_cases z : P ≤ Q
  · rw [excess_eq_zero₂.2 z]; nlinarith [exc_nonneg (N ⊓ P) Y, exc_nonneg Y (A ⊔ Q)]
  obtain ⟨T, ct, p', q'⟩ := Sys.exists_sites P Q
  obtain ⟨U, cu, u⟩ := exists_on Y
  obtain ⟨c, i, d⟩ := r.exists_cancel (le_baseConstantPart (k.inf kp kq)) kp (inf_lt_left.2 z) (ct.mono Set.inter_subset_left)
    (Class.inf _ (On.inter p' p) (On.inter q' q)) (On.inter p' p) (cs.union cu)
  have off {X : Ω.Sub Unit} (x : On S X) : On (T ∩ Sᶜ ∪ c.new)ᶜ X := by sites
  have o : On c.newᶜ Y := by sites
  have pos := c.pos
  have key := h _ (i.down (k.inf kp kq) y) ((c.down_off (off a)).ge.trans (c.down_mono (le_sup_left.trans le)))
  rw [c.excess_down_right_eq_div (off n) o, c.excess_down_left_eq_div o (off a)] at key
  simp only [pow_unit, ← GaussianFoundations.excess_eq_rank_sub_rank_inf₂, sup_eq_left.2 (inf_le_of_right_le (le_sup_right.trans le))] at key pos
  have e : P ⊓ (A ⊔ Q) = A ⊓ P ⊔ P ⊓ Q := by simpa using kernel_inf_sup (Class.top _) a p q
  have b : exc (Y ⊓ P) (A ⊔ P ⊓ Q) ≤ exc Y (A ⊔ Q) := calc
    _ ≤ exc (Y ⊓ P) (P ⊓ (A ⊔ Q)) := by rw [e]; gcongr; simp
    _ ≤ _ := by rw [excess_inf_right_of_le₂ inf_le_right]; gcongr; simp
  field_simp at key
  linear_combination key + s * b

end SteinbergRankThree.Descent
