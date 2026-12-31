import AnabelianGeometry.AbsoluteGrothendieckConjecture.ProcyclicMoments.WeightedBounds.BinomialBasis
import AnabelianGeometry.AbsoluteGrothendieckConjecture.ProcyclicMoments.WeightedBounds.TensorPowers
import AnabelianGeometry.AbsoluteGrothendieckConjecture.ProcyclicMoments.WeightedBounds.PolynomialBounds
import AnabelianGeometry.AbsoluteGrothendieckConjecture.SecondMomentCircles.OrbitSums.LatticeOrbitBound

namespace AbsoluteGrothendieck.ScaledProcyclicMoments.W
open AbsoluteGrothendieck.SecondMomentDistributions
noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem ap_eq_iff (e : ℕ) (y z : ℤ_[p]) :
    ap p e y = ap p e z ↔ ‖y - z‖ ≤ (p : ℝ) ^ (-(e : ℤ)) := by
  have : NeZero (p ^ e) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  unfold ap
  rw [PadicInt.norm_le_pow_iff_mem_span_pow, ← PadicInt.ker_toZModPow, RingHom.sub_mem_ker_iff]
  exact (ZMod.val_injective _).eq_iff

theorem ap_natCast {e K : ℕ} (h : K < p ^ e) : ap p e (K : ℤ_[p]) = K := by
  unfold ap
  rw [map_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt h]

theorem mem_cell_iff {ι : Type} (e : ℕ) (a x : Lat p ι) :
    x ∈ cell p e a ↔ ∀ l, ap p e (x l) = ap p e (a l) := by
  simp only [cell, Set.mem_ofPred_eq, ap_eq_iff]

theorem tens_del {ι : Type} [Fintype ι] (e : ℕ) (K : ι → ℕ) (x : Lat p ι) :
    tens p (del p e) K x = if ∀ l, ap p e (x l) = K l then 1 else 0 := by
  unfold tens
  split_ifs with h
  · exact Finset.prod_eq_one fun l _ => by simp [del, h l]
  · push Not at h
    obtain ⟨l, hl⟩ := h
    exact Finset.prod_eq_zero (Finset.mem_univ l) (by simp [del, hl])

theorem norm_int_le_one (z : ℤ) : ‖(z : ℂ_[p])‖ ≤ 1 := by
  rcases Int.eq_nat_or_neg z with ⟨n, rfl | rfl⟩
  · rw [Int.cast_natCast]; exact IsUltrametricDist.norm_natCast_le_one ℂ_[p] n
  · rw [Int.cast_neg, Int.cast_natCast, norm_neg]
    exact IsUltrametricDist.norm_natCast_le_one ℂ_[p] n

theorem del_real {ι : Type} [Fintype ι] (e : ℕ) (K : ι → ℕ) (hK : ∀ l, K l < p ^ e) :
    ∃ f : LocallyConstant (Lat p ι) ℂ_[p], ∀ x, f x = tens p (del p e) K x := by
  classical
  have hc := AbsoluteGrothendieck.SecondMomentDistributions.LatticeOrbitSums.orb_cell_clopen p e (fun l => (K l : ℤ_[p]))
  refine ⟨LocallyConstant.charFn ℂ_[p] hc, fun x => ?_⟩
  rw [tens_del]
  have hiff : x ∈ cell p e (fun l => (K l : ℤ_[p])) ↔ ∀ l, ap p e (x l) = K l := by
    rw [mem_cell_iff]
    simp only [ap_natCast p (hK _)]
  by_cases hx : x ∈ cell p e (fun l => (K l : ℤ_[p]))
  · rw [(LocallyConstant.charFn_eq_one ℂ_[p] x hc).2 hx, if_pos (hiff.1 hx)]
  · rw [(LocallyConstant.charFn_eq_zero ℂ_[p] x hc).2 hx, if_neg (fun h => hx (hiff.2 h))]

theorem tens_real {ι : Type} [Fintype ι] (u v : ℕ → ℤ_[p] → ℂ_[p]) (A : ℕ → ℕ → ℂ_[p]) (q q' : ℕ)
    (hu : ∀ i < q, ∀ x, u i x = ∑ j ∈ Finset.range q', A i j * v j x)
    (hv : ∀ K : ι → ℕ, (∀ l, K l < q') →
      ∃ f : LocallyConstant (Lat p ι) ℂ_[p], ∀ x, f x = tens p v K x)
    (K : ι → ℕ) (hK : ∀ l, K l < q) :
    ∃ f : LocallyConstant (Lat p ι) ℂ_[p], ∀ x, f x = tens p u K x := by
  classical
  have hJ : ∀ J ∈ Fintype.piFinset (fun _ : ι => Finset.range q'), ∀ l, J l < q' :=
    fun J hJ l => Finset.mem_range.mp (Fintype.mem_piFinset.mp hJ l)
  choose! g hg using hv
  refine ⟨∑ J ∈ Fintype.piFinset (fun _ : ι => Finset.range q'), (∏ l, A (K l) (J l)) • g J,
    fun x => ?_⟩
  rw [lc_sum_apply]
  simp only [tens, LocallyConstant.smul_apply, smul_eq_mul]
  rw [Finset.prod_congr rfl (fun l _ => hu (K l) (hK l) (x l)), Finset.prod_univ_sum]
  refine Finset.sum_congr rfl fun J hJm => ?_
  rw [hg J (hJ J hJm) x, tens, Finset.prod_mul_distrib]

end
end AbsoluteGrothendieck.ScaledProcyclicMoments.W
