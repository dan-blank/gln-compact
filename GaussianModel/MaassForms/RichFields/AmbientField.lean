import GaussianModel.MaassForms.RichFields.Cancellation
import GaussianModel.Foundations.Integers.Basic
import GaussianModel.Foundations.Slopes.Main

namespace Maass
open GaussianFoundations GaussianFoundations.Galois Lin.Sub
open GaussianFoundations.Integers (constants)
variable {L : Lin} [World L] {ι κ : Type} [Finite ι] [Finite κ] {S : Set Site} {E' E : L.Sub Unit} {X : L.Sub κ}

theorem isRich_of_hasSwaps (h : (Neutral : Class L).HasSwaps) : IsRich L := ⟨.of_hasSwaps (Integers.hasPackings le_rfl) h le_top⟩

instance (priority := 50) isRich_of_hasCopies [HasCopies L] : IsRich L := isRich_of_hasSwaps HasCopies.swaps

theorem exchangeable_of_constants_le [HasCopies L] {F : SubField L} (l : constants L ≤ F) (X : L.Sub ι) : old F X :=
  auxiliaryOperator_mono l (le_baseConstants_of_swaps (F := ⊤) (.of_hasSwaps HasCopies.swaps) trivial)

namespace Cancel
variable (c : Cancel S E' E) (h : c.In Neutral)
include h

theorem down_mem_class (e' : Bdl E') (x : Bdl X) : Bdl (c.down X) := (h.mono neutral_class_le_bdl).down e' x

theorem ht_down_le (e' : Neutral E') (x : Bdl X) (o : On c.newᶜ X) : ht (c.down X) ≤ ht X / (rk E - rk E') := by
  have b := Neutral.bdl e'; have q := Neutral.bdl h.2; have := c.off_new c.on_bot
  have : c.down X = (c.along κ).preimage (((X ⊔ E'.pow κ) ⊓ c.Q.pow κ ⊔ E'.pow κ).left _) := by
    rw [inf_sup_assoc_of_le _ le_sup_right, left_inf, Lin.Map.preimage_inf, down, left_eq_inf]
    refine le_top.trans (Lin.Map.image_le_iff.1 (le_sup_left.trans (c.range_along.le.trans ?_)))
    rw [← pow_sup, pow_left]; exact pow_mono (by order)
  have := rk_nonneg c.Q
  grw [‹c.down X = _›, Lin.Map.preimage, ht_relPreimage_le (Neutral.bdl h.along) (by in_class), Neutral.ht_eq h.along, ht_left (by in_class),
    ht_sup_neutral (by in_class) (Neutral.pow e'), ht_inf_pow (by in_class) q (On.indep_compl c.on_Q (by in_class)).symm,
    ht_sup_neutral x (Neutral.pow e'), Neutral.ht_eq h.2, Nat.card_fin, le_div_iff₀ c.pos]
  linear_combination ht X * c.scale

end Cancel
end Maass
