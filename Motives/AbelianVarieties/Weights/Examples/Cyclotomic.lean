import Motives.AbelianVarieties.Weights.Examples.Basic

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Weights.Examples
open Weights.Statement NumberField Filter Polynomial Topology

variable (ℓ : ℕ) [hℓ : Fact ℓ.Prime]

def cyc : AbsoluteGaloisGroupOfRationals →* ℤ_[ℓ] :=
  (Units.coeHom _).comp ((cyclotomicCharacter (AlgebraicClosure ℚ) ℓ).comp (MulSemiringAction.toRingAut AbsoluteGaloisGroupOfRationals _))

theorem eq_of_sub_mem {S : Type} [CommRing S] [IsDomain S] {P : Ideal S} {x y : S} {m : ℕ}
    (hx : x ^ m = 1) (hy : y ^ m = 1) (hm : (m : S) ∉ P) (h : x - y ∈ P) : x = y := by
  have h1 := geom_sum₂_mul x y m
  rw [hx, hy, sub_self, mul_eq_zero, sub_eq_zero] at h1
  refine h1.resolve_left fun h1 => hm ?_
  have m0 : m ≠ 0 := by rintro rfl; simp at hm
  have h2 := congr(Ideal.Quotient.mk P $h1)
  simp only [map_sum, map_mul, map_pow, Ideal.Quotient.eq.2 h, geom_sum₂_self, map_zero] at h2
  rw [(((IsUnit.of_pow_eq_one hy m0).map _).pow _).mul_left_eq_zero] at h2
  exact Ideal.Quotient.eq_zero_iff_mem.1 (by simpa using h2)

variable {ℓ} in
theorem cyc_eq {p e : ℕ} (hp : p.Prime) (ne : p ≠ ℓ) {σ : AbsoluteGaloisGroupOfRationals} {P : Ideal (𝓞 (AlgebraicClosure ℚ))}
    (hP : P.IsPrime) (hpP : ↑p ∈ P) (h : ∀ x, σ • x - x ^ e ∈ P) : cyc ℓ σ = e := by
  refine PadicInt.ext_of_toZModPow.1 fun n => ?_
  have pos := hℓ.out.pos
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot (AlgebraicClosure ℚ) (ℓ ^ n)
  let z : 𝓞 (AlgebraicClosure ℚ) := ⟨ζ, hζ.isIntegral (by positivity)⟩
  have hz : z ^ ℓ ^ n = 1 := RingOfIntegers.ext hζ.1
  have hn : ((ℓ ^ n : ℕ) : 𝓞 (AlgebraicClosure ℚ)) ∉ P := fun hn =>
    ne (eq_of_mem hP hp hℓ.out hpP (hP.mem_of_pow_mem n (by simpa using hn)))
  have h1 : σ ζ = ζ ^ e := RingOfIntegers.ext_iff.1 (eq_of_sub_mem
    (by rw [← smul_pow', hz, smul_one]) (by rw [pow_right_comm, hz, one_pow]) hn (h z))
  have h3 : σ ζ = ζ ^ ((cyc ℓ σ).toZModPow n).val := cyclotomicCharacter.spec ℓ σ.toRingEquiv ζ hζ.1
  have h4 := ((hζ.isOfFinOrder (by positivity)).pow_eq_pow_iff_modEq).1 (h3.symm.trans h1)
  rw [← hζ.eq_orderOf, ← ZMod.natCast_eq_natCast_iff] at h4
  simpa using h4

variable {ℓ} in
theorem cyc_frobenius {p : ℕ} (hp : p.Prime) (ne : p ≠ ℓ) {σ : AbsoluteGaloisGroupOfRationals} (h : IsFrobenius p σ) : cyc ℓ σ = p := by
  obtain ⟨P, hP, hpP, h⟩ := h
  exact cyc_eq hp ne hP hpP h

variable {ℓ} in
theorem cyc_inertia {p : ℕ} (hp : p.Prime) (ne : p ≠ ℓ) {σ : AbsoluteGaloisGroupOfRationals} (h : IsInertia p σ) : cyc ℓ σ = 1 := by
  obtain ⟨P, hP, hpP, h⟩ := h
  simpa using cyc_eq (e := 1) hp ne hP hpP (by simpa using h)

end Weights.Examples
