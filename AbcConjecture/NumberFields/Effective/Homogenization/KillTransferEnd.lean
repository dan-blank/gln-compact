import AbcConjecture.NumberFields.Effective.Homogenization.TruncatedWittVectors

noncomputable section
namespace AbcNumberFields.E.Homog
open AbcFoundations AbcFoundations.WittJets.WittPolynomials MvPolynomial

variable {p : ℕ} [Fact p.Prime]

section general

theorem ev_congr_of_truncate {ι K S : Type} [CommRing K] [CommRing S] [Algebra K S] {n : ℕ}
    {z w : Pt p ι S} (h : ∀ l, WittVector.truncate n (z l) = WittVector.truncate n (w l))
    (P : O K (fun _ : ι => n)) : ev K (fun _ : ι => n) z P = ev K (fun _ : ι => n) w P := by
  have hc : (fun v : Var (fun _ : ι => n) => (z v.1.1).coeff v.1.2) = fun v => (w v.1.1).coeff v.1.2 := by
    funext v
    have := congrArg (TruncatedWittVector.coeff ⟨v.1.2, v.2⟩) (h v.1.1)
    simpa [WittVector.coeff_truncate] using this
  unfold ev
  rw [hc]

theorem ev_ev {ι ι' K : Type} [CommRing K] {dep : ι → ℕ} {dep' : ι' → ℕ} (z : Pt p ι' K)
    (R : Pt p ι (O K dep')) (P : O K dep) :
    ev K dep' z (ev K dep R P) = ev K dep (Pt.map (ev K dep' z).toRingHom R) P := by
  change (ev K dep' z).comp (aeval fun v : Var dep => (R v.1.1).coeff v.1.2) P = _
  rw [MvPolynomial.comp_aeval]
  simp only [ev, Pt.map, WittVector.map_coeff]
  rfl

end general

section scale
variable {ι φ : Type} {s : ℕ} {K : Type} [Field K]

theorem truncate_map_ev_nu [CharP K p] {n : ℕ} (x : Pt p (Tw' ι φ s) K) (hx : (x tT).coeff 0 = 1) :
    1 + WittVector.truncate n (WittVector.map (ev K (fun _ : Tw' ι φ s => n) x).toRingHom
        (nuH (ι := ι) (φ := φ) (s := s) p K n)) = WittVector.truncate n (x tT) ∧
      WittVector.truncate n (WittVector.map (ev K (fun _ : Tw' ι φ s => n) x).toRingHom
        (nuH (ι := ι) (φ := φ) (s := s) p K n)) ^ n = 0 := by
  set y : WittVector p K := WittVector.mk p fun j => if j + 1 < n then (x tT).coeff (j + 1) else 0 with hy
  have hV : WittVector.map (ev K (fun _ : Tw' ι φ s => n) x).toRingHom (nuH (ι := ι) (φ := φ) (s := s) p K n) =
      WittVector.verschiebung y := by
    ext j
    rw [WittVector.map_coeff]
    rcases j with _ | j
    · simp [nuH, WittVector.verschiebung_coeff_zero]
    · rw [WittVector.verschiebung_coeff_succ]
      by_cases h : j + 1 < n
      · simp only [nuH, hy, WittVector.coeff_mk, dif_pos (show 0 < j + 1 ∧ j + 1 < n from ⟨Nat.succ_pos j, h⟩),
          if_pos h]
        simp only [ev, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
        exact aeval_X _ _
      · simp [nuH, hy, h]
  refine ⟨?_, ?_⟩
  · rw [hV, ← map_one (WittVector.truncate n), ← map_add]
    refine TruncatedWittVector.ext fun i => ?_
    rw [WittVector.coeff_truncate, WittVector.coeff_truncate, WittVector.coeff_add_of_disjoint]
    · rcases i with ⟨_ | i, hi⟩
      · simp [WittVector.verschiebung_coeff_zero, hx]
      · simp [WittVector.verschiebung_coeff_succ, hy, hi, WittVector.one_coeff_eq_of_pos]
    · intro j
      rcases j with _ | j
      · exact Or.inr (WittVector.verschiebung_coeff_zero _)
      · exact Or.inl (WittVector.one_coeff_eq_of_pos p K _ (Nat.succ_pos _))
  · rw [hV, ← map_pow, truncate_verschiebung_pow]

theorem truncate_map_universal_mul_inverseSeries [CharP K p] {n : ℕ} (k : ℕ) (τ : ι → ℝ) (x : Pt p (Tw' ι φ s) K)
    (hx : (x tT).coeff 0 = 1) (l : ι) :
    ∃ b, WittVector.truncate n (WittVector.map (ev K (fun _ : Tw' ι φ s => n) x).toRingHom
        (uni p (fun _ : Tw' ι φ s => n) K (Sum.inl l) * bK (ι := ι) (φ := φ) (s := s) p K n (kap n k τ l))) =
      WittVector.truncate n (x (Sum.inl l)) * b ∧ WittVector.truncate n (x tT) ^ kap n k τ l * b = 1 := by
  obtain ⟨h1, hmn⟩ := truncate_map_ev_nu (n := n) x hx
  refine ⟨∑ i ∈ Finset.range n, (((-1 : ℤ) ^ i * ((kap n k τ l + i - 1).choose i : ℤ) : ℤ) :
      TruncatedWittVector p n K) * WittVector.truncate n (WittVector.map (ev K (fun _ : Tw' ι φ s => n) x).toRingHom
        (nuH (ι := ι) (φ := φ) (s := s) p K n)) ^ i, ?_, ?_⟩
  · rw [map_mul, map_mul]
    congr 1
    · refine TruncatedWittVector.ext fun i => ?_
      simp only [WittVector.coeff_truncate, WittVector.map_coeff, uni, WittVector.coeff_mk, dif_pos i.2]
      simp only [ev, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
      erw [aeval_X]
    · simp only [bK, map_sum, map_mul, map_intCast, map_pow]
  · rw [← h1]
    exact one_add_pow_mul_sum_choose hmn _

end scale

end AbcNumberFields.E.Homog
