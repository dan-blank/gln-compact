import GaussianModel.MaassForms.RichFields.Stack
import GaussianModel.Foundations.Flag.Main
import GaussianModel.Foundations.Motives.FlagGeometry.TensorFactors
import GaussianModel.MaassForms.Variety.Axiomatic.Counting.ExtremeSlopes
import GaussianModel.MaassForms.Variety.Hull.Product

namespace Maass.Gauss
open GaussianFoundations GaussianFoundations.Galois Lin.Sub MeasureTheory Set Varieties.Printed.Counting

variable {L : Lin} [World L] {x y z : GaussianFoundations.Flag (L.Sub Unit)} {A A' B B' Y Z : L.Sub Unit} {S S' : Set Site} {a b s T T' η η' Λ : ℝ}
  {Φ Ψ : (ℝ → L.Sub Unit → ℝ) → ℝ}

theorem rk_inf_layer (y : On S Y) (a : On S A) (a' : On S A') (z : On Sᶜ Z) (b : On Sᶜ B) (l : A ≤ A') :
    rk (Y ⊓ Z ⊓ (A ⊔ A' ⊓ B)) = rk (Y ⊓ A) * rk Z + (rk (Y ⊓ A') - rk (Y ⊓ A)) * rk (Z ⊓ B) := by
  have e (U V : L.Sub Unit) : exc U V = rk U - rk (U ⊓ V) := by rw [exc]; linarith [rk_sup_add_inf U V]
  have := excess_inf_sup_of_on_compl₂ (Class.inf _ y a') a z b
  rw [e, e, e, show Y ⊓ A' ⊓ A = Y ⊓ A by order, (On.indep_compl (Class.inf _ y a') z).rk_inf] at this
  rw [inf_comm A', ← sup_inf_assoc_of_le _ l, show Y ⊓ Z ⊓ ((A ⊔ B) ⊓ A') = Y ⊓ A' ⊓ Z ⊓ (A ⊔ B) by ac_rfl]
  linarith

theorem meanOn_layer (s : ∀ t, On S (y t)) (o : ∀ t, On Sᶜ (z t)) (a : On S A) (a' : On S A') (b : On Sᶜ B) (l : A ≤ A') :
    (y + z).meanOn (A ⊔ A' ⊓ B) = y.meanOn A + rk B * (y.meanOn A' - y.meanOn A) + (rk A * z.mean + (rk A' - rk A) * z.meanOn B) := by
  have F := Flag.factors_on (L := L) (disjoint_compl_right (a := S))
  have v := (F.left.ind a).add (F.left.ind a') F.left F.closed_left
  have w := F.right.ind b
  have ae := Flag.Integrates.zero.ae_eq (Flag.integrates_pair_add y z (.ind A + .ind A' + .ind B)) (fun t => sub_nonneg.2 (Flag.le_meanOn_add ..)) (by
    rw [F.pair_add s o v w, Flag.pair_comm y (_ + .ind B), F.pair_add_left v w s, Flag.pair_comm z (_ + _), add_comm _ (Flag.ind B),
      F.symm.pair_add_left w v o, Flag.pair_comm _ y, Flag.pair_comm _ z]
    linarith)
  obtain ⟨t, e, m⟩ := (Measure.dense_of_ae ae).exists_between one_lt_two
  have step : (Flag.ind A + .ind A' + .ind B) t = A ⊔ A' ⊓ B := by
    obtain ⟨c, rfl⟩ : ∃ c, t = 1 + 3 * c := ⟨(t - 1) / 3, by ring⟩
    have p : ¬c ≤ 0 := by grind
    have q : c ≤ 1 := by grind
    have r : ¬1 + c ≤ 0 := by grind
    have up (i j k) (h : i + j + k ≤ 1 + 3 * c) := (Flag.add_le_sup (.ind A + .ind A') (.ind B) h).trans (sup_le_sup_right (Flag.add_le_sup _ _ le_rfl) _)
    have down (i j k) (h : 1 + 3 * c ≤ i + j + k) := (inf_le_inf_right _ (Flag.inf_le_add _ _ le_rfl)).trans (Flag.inf_le_add (.ind A + .ind A') (.ind B) h)
    refine le_antisymm ?_ (sup_le ?_ ?_)
    · rw [inf_comm A', ← sup_inf_assoc_of_le _ l]
      exact le_inf (by simpa [Flag.ind_apply, p, q, r] using up c (1 + c) c (by linarith)) (by simpa [Flag.ind_apply, p, q, r, l] using up c c (1 + c) (by linarith))
    · simpa [Flag.ind_apply, l, zero_lt_one.not_ge] using down 1 1 0 (by grind)
    · simpa [Flag.ind_apply, zero_lt_one.not_ge] using down 0 1 1 (by grind)
  rw [mem_setOf, step, eq_comm, sub_eq_zero] at e
  rw [e]
  have r := rk_inf_layer (Class.top _) a a' (Class.top _) b l
  congr 1
  · refine (y.integrates_meanOn _).unique ((y.integrates_meanOn A).add (((y.integrates_meanOn A').sub (y.integrates_meanOn A)).mul _)) fun t => ?_
    have := rk_inf_layer (s t) a a' (Class.top _) b l
    simp at this r; split_ifs <;> linarith
  · refine (z.integrates_meanOn _).unique ((z.integrates_mean.mul _).add ((z.integrates_meanOn B).mul _)) fun t => ?_
    have := rk_inf_layer (Class.top _) a a' (o t) b l
    simp at this r ⊢; split_ifs <;> linarith

inductive Chain (S : Set Site) (T η : ℝ) : L.Sub Unit → L.Sub Unit → ((ℝ → L.Sub Unit → ℝ) → ℝ) → Prop
  | piece {A B : L.Sub Unit} (s : ℝ) : IsSubbundlePair A B → On S A → On S B → |s| ≤ T → ht A - ht B = s * (rk B - rk A) → SlopesLe 0 A B (s + η) →
    Chain S T η A B fun g => g s B - g s A
  | append {A B C Φ Ψ} : Chain S T η A B Φ → Chain S T η B C Ψ → Chain S T η A C fun g => Φ g + Ψ g

namespace Chain

section
variable (c : Chain S T η A B Φ)
include c

theorem le : A ≤ B := by
  induction c with
  | piece _ h => exact h.le
  | append _ _ p q => exact p.trans q

end

end Chain
end Maass.Gauss
