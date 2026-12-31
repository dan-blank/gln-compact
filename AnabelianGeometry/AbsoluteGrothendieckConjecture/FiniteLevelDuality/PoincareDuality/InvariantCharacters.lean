import AnabelianGeometry.AbsoluteGrothendieckConjecture.FiniteLevelDuality.PoincareDuality.Statements
import AnabelianGeometry.PadicSection.Covers.Heisenberg

namespace AbsoluteGrothendieck.DualityKoszulLatticeNorm
noncomputable section
variable (p : ℕ) [Fact p.Prime]

section
open MainClauses.AnabelianReciprocity.PadicSection.Covers (exists_mem_center_orderOf_eq)
variable {Q : Type} [Group Q] [Finite Q]

theorem exists_invariant_character_of_normal_lt (hQ : IsPGroup p Q) (N₀ N : Subgroup Q) [N₀.Normal] [N.Normal] (hlt : N₀ < N) :
    ∃ χ : Q → ZMod p, (∀ a ∈ N, ∀ b ∈ N, χ (a * b) = χ a + χ b) ∧
      (∀ g, ∀ y ∈ N, χ (g * y * g⁻¹) = χ y) ∧ (∀ y ∈ N₀, χ y = 0) ∧ ∃ y ∈ N, χ y ≠ 0 := by
  classical
  have : Finite (Subgroup Q) := Finite.of_injective _ SetLike.coe_injective
  obtain ⟨M, hM⟩ := (Set.toFinite {M : Subgroup Q | M.Normal ∧ N₀ ≤ M ∧ M < N}).exists_maximal
    ⟨N₀, inferInstance, le_rfl, hlt⟩
  have hM1 : M.Normal ∧ N₀ ≤ M ∧ M < N := hM.1
  obtain ⟨hMn, hN₀M, hMN⟩ := hM1
  have := hMn
  obtain ⟨n₁, hn₁N, hn₁M⟩ := SetLike.exists_of_lt hMN
  have hN'n : (N.map (QuotientGroup.mk' M)).Normal :=
    Subgroup.Normal.map inferInstance _ (QuotientGroup.mk'_surjective (N := M))
  have hN' : N.map (QuotientGroup.mk' M) ≠ ⊥ := by
    intro h
    apply hn₁M
    have h2 : QuotientGroup.mk' M n₁ ∈ N.map (QuotientGroup.mk' M) :=
      Subgroup.mem_map_of_mem _ hn₁N
    rw [h, Subgroup.mem_bot] at h2
    exact (QuotientGroup.eq_one_iff n₁).mp h2
  obtain ⟨x, hxN', hxc, hxo⟩ := exists_mem_center_orderOf_eq (p := p) (hQ.to_quotient M) _ hN'
  obtain ⟨n₀, hn₀N, hn₀x⟩ := Subgroup.mem_map.mp hxN'
  have hZn : (Subgroup.zpowers x).Normal := ⟨fun y hy g => by
    have hyc : y ∈ Subgroup.center (Q ⧸ M) := (Subgroup.zpowers_le.mpr hxc) hy
    rw [Subgroup.mem_center_iff] at hyc
    rw [hyc g, mul_inv_cancel_right]
    exact hy⟩
  have hKn : ((Subgroup.zpowers x).comap (QuotientGroup.mk' M)).Normal :=
    Subgroup.Normal.comap hZn _
  have hMK : M ≤ (Subgroup.zpowers x).comap (QuotientGroup.mk' M) := by
    intro m hm
    rw [Subgroup.mem_comap]
    have h2 : QuotientGroup.mk' M m = 1 := (QuotientGroup.eq_one_iff m).mpr hm
    rw [h2]
    exact Subgroup.one_mem _
  have hKN : (Subgroup.zpowers x).comap (QuotientGroup.mk' M) ≤ N := by
    intro g hg
    have hg' : QuotientGroup.mk' M g ∈ N.map (QuotientGroup.mk' M) :=
      (Subgroup.zpowers_le.mpr hxN') (Subgroup.mem_comap.mp hg)
    obtain ⟨n, hn, hfn⟩ := Subgroup.mem_map.mp hg'
    have hz : n⁻¹ * g ∈ M := by
      rw [← QuotientGroup.eq_one_iff]
      show QuotientGroup.mk' M (n⁻¹ * g) = 1
      rw [map_mul, map_inv, hfn, inv_mul_cancel]
    rw [← mul_inv_cancel_left n g]
    exact N.mul_mem hn (hMN.le hz)
  have hn₀K : n₀ ∈ (Subgroup.zpowers x).comap (QuotientGroup.mk' M) := by
    rw [Subgroup.mem_comap, hn₀x]
    exact Subgroup.mem_zpowers x
  have hn₀M : n₀ ∉ M := by
    intro h
    have h2 : QuotientGroup.mk' M n₀ = 1 := (QuotientGroup.eq_one_iff n₀).mpr h
    rw [hn₀x] at h2
    rw [h2, orderOf_one] at hxo
    exact (Fact.out : p.Prime).one_lt.ne hxo
  have hNK : N ≤ (Subgroup.zpowers x).comap (QuotientGroup.mk' M) := by
    by_contra hNK
    have hKlt : (Subgroup.zpowers x).comap (QuotientGroup.mk' M) < N :=
      lt_of_le_of_ne hKN (fun h => hNK (h ▸ le_rfl))
    have hKM := hM.2 (show ((Subgroup.zpowers x).comap (QuotientGroup.mk' M)).Normal ∧
      N₀ ≤ (Subgroup.zpowers x).comap (QuotientGroup.mk' M) ∧
      (Subgroup.zpowers x).comap (QuotientGroup.mk' M) < N from ⟨hKn, hN₀M.trans hMK, hKlt⟩) hMK
    exact hn₀M (hKM hn₀K)
  have hNx : ∀ a ∈ N, ∃ k : ℤ, QuotientGroup.mk' M a = x ^ k := by
    intro a ha
    obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp (Subgroup.mem_comap.mp (hNK ha))
    exact ⟨k, hk.symm⟩
  let χ : Q → ZMod p := fun q =>
    if h : QuotientGroup.mk' M q ∈ Subgroup.zpowers x then
      ((Classical.choose (Subgroup.mem_zpowers_iff.mp h) : ℤ) : ZMod p) else 0
  have hχ : ∀ q (k : ℤ), QuotientGroup.mk' M q = x ^ k → χ q = k := by
    intro q k hk
    have h : QuotientGroup.mk' M q ∈ Subgroup.zpowers x := by
      rw [hk]; exact Subgroup.zpow_mem_zpowers x k
    simp only [χ, dif_pos h]
    have hc : x ^ (Classical.choose (Subgroup.mem_zpowers_iff.mp h)) = x ^ k :=
      (Classical.choose_spec (Subgroup.mem_zpowers_iff.mp h)).trans hk
    rw [zpow_eq_zpow_iff_modEq, hxo] at hc
    exact (ZMod.intCast_eq_intCast_iff _ _ p).mpr hc
  refine ⟨χ, ?_, ?_, ?_, n₀, hn₀N, ?_⟩
  · intro a ha b hb
    obtain ⟨i, hi⟩ := hNx a ha
    obtain ⟨j, hj⟩ := hNx b hb
    rw [hχ (a * b) (i + j) (by rw [map_mul, hi, hj, zpow_add]), hχ a i hi, hχ b j hj]
    push_cast
    ring
  · intro g y hy
    obtain ⟨i, hi⟩ := hNx y hy
    have hc : x ^ i ∈ Subgroup.center (Q ⧸ M) := Subgroup.zpow_mem _ hxc i
    rw [Subgroup.mem_center_iff] at hc
    rw [hχ y i hi, hχ (g * y * g⁻¹) i (by rw [map_mul, map_mul, map_inv, hi, hc, mul_inv_cancel_right])]
  · intro y hy
    have h2 : QuotientGroup.mk' M y = x ^ (0 : ℤ) := by
      rw [zpow_zero]; exact (QuotientGroup.eq_one_iff y).mpr (hN₀M hy)
    rw [hχ y 0 h2, Int.cast_zero]
  · rw [hχ n₀ 1 (by rw [hn₀x, zpow_one]), Int.cast_one]
    exact one_ne_zero
end

end
end AbsoluteGrothendieck.DualityKoszulLatticeNorm
