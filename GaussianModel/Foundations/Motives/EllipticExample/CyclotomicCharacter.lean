import GaussianModel.Foundations.Statement.GaloisSystems

noncomputable section
namespace GaussianFoundations.Motives
open NumberField Polynomial Filter

variable (ℓ : ℕ) [hℓ : Fact ℓ.Prime]

theorem Example.cyclotomic_eq {p n : ℕ} (hp : p.Prime) (ne : p ≠ ℓ) {σ : GalQ} {𝔭 : Ideal (𝓞 Qbar)} [𝔭.IsPrime] (m : (p : 𝓞 Qbar) ∈ 𝔭)
    (h : ∀ x, σ • x - x ^ n ∈ 𝔭) : (cyclotomicCharacter Qbar ℓ σ.toRingEquiv).1 = n := by
  refine PadicInt.ext_of_toZModPow.1 fun k => ?_
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot Qbar (ℓ ^ k)
  let f := Ideal.Quotient.mk 𝔭
  have : CharP (𝓞 Qbar ⧸ 𝔭) p := (CharP.charP_iff_prime_eq_zero hp).2 (by simpa using Ideal.Quotient.eq_zero_iff_mem.2 m)
  have : NeZero ((ℓ ^ k : ℕ) : 𝓞 Qbar ⧸ 𝔭) := .of_not_dvd _ (p := p) fun e => ne (Nat.prime_eq_prime_of_dvd_pow hp hℓ.out e)
  have prim : IsPrimitiveRoot (f hζ.toInteger) (ℓ ^ k) := isRoot_cyclotomic_iff.1 <| by
    simpa only [map_cyclotomic] using (hζ.toInteger_isPrimitiveRoot.isRoot_cyclotomic (NeZero.pos _)).map (f := f)
  have e := Ideal.Quotient.eq.2 (h hζ.toInteger)
  rw [show σ • hζ.toInteger = hζ.toInteger ^ _ from Subtype.ext (cyclotomicCharacter.spec ℓ σ.toRingEquiv ζ hζ.pow_eq_one), map_pow, map_pow,
    (prim.isOfFinOrder (NeZero.ne _)).pow_eq_pow_iff_modEq, ← prim.eq_orderOf, ← ZMod.natCast_eq_natCast_iff] at e
  simpa using e

end GaussianFoundations.Motives
