import Mathlib
import AnabelianGeometry.Foundations.FunctionFields.Places.Discrete
import AnabelianGeometry.Foundations.FunctionFields.ZeroBound.Main

noncomputable section

namespace PadicSections
namespace G

open B

theorem finite_zeros_of_transcendental {ka K : Type} [Field ka] [Field K] [Algebra ka K] (hF : IsFunField ka K)
    {z : K} (hz : Transcendental ka z) : {V : HPlace ka K | V.1.valuation z < 1}.Finite := by
  classical
  by_contra hinf
  obtain ⟨T, hT, hTc⟩ := Set.Infinite.exists_subset_card_eq hinf
    (Module.finrank (IntermediateField.adjoin ka ({z} : Set K)) K + 1)
  let D : HDiv ka K := ∑ V ∈ T, Finsupp.single V 1
  have hDV : ∀ V, D V = if V ∈ T then 1 else 0 := by
    intro V; simp [D, Finsupp.finsetSum_apply, Finsupp.single_apply]
  have h0 : 0 ≤ D := by
    rw [Finsupp.le_def]; intro V; rw [hDV]; split_ifs <;> simp
  have hc : ∀ (V : HPlace ka K) (t : K), IsUnif V t → 0 < D V →
      V.1.valuation z ≤ V.1.valuation t ^ D V := by
    intro V t ht hpos
    rw [hDV] at hpos ⊢
    split_ifs at hpos ⊢ with hV
    · rw [zpow_one]; exact ht.2 _ (hT hV)
    · simp at hpos
  have hb := PadicSections.H.zeroCountLeDegreeOnZeros_holds ka K hF z hz D h0 hc
  have hs : ∀ V : HPlace ka K, HDiv.deg (Finsupp.single V (1 : ℤ)) = V.deg := fun V => by
    simp [HDiv.deg, Finsupp.sum_single_index]
  have hdD : D.deg = ∑ V ∈ T, (V.deg : ℤ) := by
    change degHom ka K D = _
    rw [map_sum]
    exact Finset.sum_congr rfl fun V _ => hs V
  have hdeg : (T.card : ℤ) ≤ D.deg := by
    rw [hdD, Finset.card_eq_sum_ones, Nat.cast_sum]
    exact Finset.sum_le_sum fun V _ => by
      have := (PadicSections.H.placesDiscreteFiniteDegree_holds ka K hF V).2
      simp only [Nat.cast_one]; exact_mod_cast this
  rw [hTc] at hdeg; push_cast at hdeg; omega

end G
end PadicSections
