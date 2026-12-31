import Functoriality.SmallRank.GaloisRepresentations.ImprimitiveImage.ArithmeticStatement
import Functoriality.SmallRank.GaloisRepresentations.ImprimitiveImage.FrobeniusElements
section

namespace ImprimitiveImage

universe u

theorem split_val {m n : ℕ} (hm : m.Prime) (hn : n ≠ 0) :
    ∃ n', n = m ^ padicValNat m n * n' ∧ Nat.Coprime m n' := by
  have := Fact.mk hm
  obtain ⟨n', h⟩ := pow_padicValNat_dvd (p := m) (n := n)
  refine ⟨n', h, (Nat.Prime.coprime_iff_not_dvd hm).mpr fun hd => ?_⟩
  refine pow_succ_padicValNat_not_dvd (p := m) hn ?_
  rw [pow_succ]
  conv_rhs => rw [h]
  exact mul_dvd_mul_left _ hd

theorem pow_dvd_order {H : Type*} [Group H] [Finite H] {m r b f f' : ℕ} (hm : m.Prime) (x : H)
    (hf : f = m ^ b * f') (hf' : Nat.Coprime m f') (h : m ^ (r + b) ∣ orderOf x) :
    m ^ r ∣ orderOf (x ^ f) := by
  have h1 : orderOf x ∣ f * orderOf (x ^ f) := by
    apply orderOf_dvd_of_pow_eq_one
    rw [pow_mul, pow_orderOf_eq_one]
  have h2 := h.trans h1
  nth_rewrite 1 [hf] at h2
  rw [pow_add, mul_comm, mul_assoc] at h2
  exact (hf'.pow_left r).dvd_of_dvd_mul_left
    (Nat.dvd_of_mul_dvd_mul_left (pow_pos hm.pos b) h2)

theorem residueCardOrderValuation_holds : ResidueCardOrderValuation.{u} := by
  intro G Γ _ _ _ m t p f ν ε g₀ hm ht hf hmod hp hε
  have := Fact.mk ht
  have hp0 : (p : ZMod t) ≠ 0 := fun h => hp ⟨0, by rw [h, zero_pow hm.ne_zero]⟩
  set a := padicValNat m (Nat.card Γ) with ha
  let P : (ZMod t)ˣ := Units.mk0 _ hp0
  obtain ⟨γ, hγ⟩ := IsCyclic.exists_monoid_generator (α := (ZMod t)ˣ)
  obtain ⟨j, hj⟩ := hγ P
  have hγo : orderOf γ = t - 1 := by
    rw [orderOf_eq_card_of_forall_mem_powers hγ, Nat.card_eq_fintype_card, ZMod.card_units]
  have hjm : Nat.Coprime m j := by
    refine (Nat.Prime.coprime_iff_not_dvd hm).mpr ?_
    rintro ⟨i, rfl⟩
    refine hp ⟨((γ ^ i : (ZMod t)ˣ) : ZMod t), ?_⟩
    have := congrArg Units.val hj
    simp only [P, Units.val_mk0] at this
    rw [← this, ← Units.val_pow_eq_pow_val, ← pow_mul, mul_comm]
  have h1 : m ^ (a + 1 + padicValNat m f) ∣ orderOf P := by
    rw [← hj]
    refine pow_dvd_order (b := 0) hm γ (by simp) hjm ?_
    rw [hγo]
    exact (Nat.modEq_iff_dvd' ht.one_le).mp hmod.symm
  obtain ⟨f', hf1, hf2⟩ := split_val hm (show f ≠ 0 by omega)
  have h2 := pow_dvd_order hm P hf1 hf2 h1
  have ho : orderOf ((p : ZMod t) ^ f) = orderOf (P ^ f) := by
    rw [← orderOf_units]; simp [P]
  have hx : orderOf (ε g₀) = orderOf (P ^ f) := by
    rcases hε with h | h
    · congr 1; ext; simpa [P] using h
    · rw [← orderOf_inv, ← map_inv]; congr 1; ext
      rw [h]; simp [P]
  obtain ⟨o', ho1, ho2⟩ := split_val hm (orderOf_pos (P ^ f)).ne'
  set c := padicValNat m (orderOf (P ^ f))
  have hc : a + 1 ≤ c := by
    rw [ho1] at h2
    exact (Nat.pow_dvd_pow_iff_le_right hm.one_lt).mp ((ho2.pow_left _).dvd_of_dvd_mul_right h2)
  obtain ⟨n', hn1, hn2⟩ := split_val hm (Nat.card_pos (α := Γ)).ne'
  refine ⟨c, o', ho.trans ho1, (Nat.Prime.coprime_iff_not_dvd hm).mp ho2, hc, ?_, ?_⟩
  · rw [map_pow, mul_assoc, pow_mul, pow_card_eq_one', one_pow]
  · have hk : Nat.card Γ * o' * m ^ (c - 1 - a) = (m ^ (c - 1) * o') * n' := by
      conv_lhs => rw [hn1, ← ha]
      rw [show c - 1 = a + (c - 1 - a) by omega, pow_add, show a + (c - 1 - a) - a = c - 1 - a by omega]
      ring
    have ho0 : o' ≠ 0 := by
      rintro rfl
      exact (orderOf_pos (P ^ f)).ne' (by simpa using ho1)
    have hpos : m ^ (c - 1) * o' ≠ 0 := mul_ne_zero (pow_ne_zero _ hm.ne_zero) ho0
    have e : orderOf (ε g₀) = (m ^ (c - 1) * o') * m := by
      rw [hx, ho1, show c = (c - 1) + 1 by omega, pow_succ, Nat.add_sub_cancel]
      ring
    have h3 : orderOf (ε g₀ ^ (m ^ (c - 1) * o')) = m := by
      rw [orderOf_pow_of_dvd hpos (e ▸ dvd_mul_right _ _), e,
        Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero hpos)]
    rw [map_pow, hk, pow_mul, Nat.Coprime.orderOf_pow (by rwa [h3]), h3]

end ImprimitiveImage
end
section

namespace ImprimitiveImage

open TensorProduct

universe u

theorem inj_of_dim {C B : Type*} [CommRing C] [CommRing B] [IsDomain C] (f : C →+* B)
    (hf : Function.Surjective f) (n : ℕ) (hC : ringKrullDim C = n) (hB : (n : WithBot ℕ∞) ≤ ringKrullDim B) :
    Function.Injective f := by
  rw [injective_iff_map_eq_zero]
  intro r hr
  by_contra h0
  have h := ringKrullDim_succ_le_of_surjective f hf (mem_nonZeroDivisors_of_ne_zero h0) hr
  have h2 : (n : WithBot ℕ∞) + 1 ≤ n := le_trans (by gcongr) (hC ▸ h)
  norm_cast at h2
  omega

theorem dim_ps_one (R : Type*) [CommRing R] [IsNoetherianRing R] :
    ringKrullDim (PowerSeries R) = ringKrullDim R + 1 := by
  have hX : (PowerSeries.X : PowerSeries R) ∈ Ring.jacobson (PowerSeries R) := by
    rw [← Ideal.jacobson_bot, Ideal.mem_jacobson_bot]
    intro y
    rw [PowerSeries.isUnit_iff_constantCoeff]
    simp
  have hreg : IsSMulRegular (PowerSeries R) (PowerSeries.X : PowerSeries R) := by
    intro a b hab
    exact PowerSeries.X_mul_injective hab
  rw [← ringKrullDim_quotient_span_singleton_succ_eq_ringKrullDim_of_mem_jacobson hreg hX]
  congr 1
  have hk : Ideal.span {(PowerSeries.X : PowerSeries R)} = RingHom.ker PowerSeries.constantCoeff := by
    ext a
    rw [Ideal.mem_span_singleton, PowerSeries.X_dvd_iff, RingHom.mem_ker]
  rw [hk]
  exact ringKrullDim_eq_of_ringEquiv
    (RingHom.quotientKerEquivOfSurjective (fun a => ⟨PowerSeries.C a, by simp⟩))

theorem dim_ps (R : Type*) [CommRing R] [IsNoetherianRing R] (n : ℕ) :
    ringKrullDim (MvPowerSeries (Fin n) R) = ringKrullDim R + n := by
  induction n with
  | zero => simp [ringKrullDim_eq_of_ringEquiv (MvPowerSeries.isEmptyEquiv (Fin 0) R).toRingEquiv]
  | succ n ih =>
    rw [ringKrullDim_eq_of_ringEquiv (MvPowerSeries.finSuccEquiv R n).toRingEquiv, dim_ps_one, ih,
      Nat.cast_succ, add_assoc]

end ImprimitiveImage
end
