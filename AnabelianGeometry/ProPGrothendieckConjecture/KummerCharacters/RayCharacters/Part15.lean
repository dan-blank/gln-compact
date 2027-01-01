import AnabelianGeometry.ProPGrothendieckConjecture.KummerCharacters.LogarithmMatrixZeroBlocks
import ForMathlib.Compatibility.MemLp
import AnabelianGeometry.ProPGrothendieckConjecture.MeasureValuedCocycles.Places.Part06
import AnabelianGeometry.ProPGrothendieckConjecture.MeasureValuedCocycles.Reciprocity.FrobeniusExistence
import AnabelianGeometry.ProPGrothendieckConjecture.MeasureValuedCocycles.Reciprocity.CyclotomicFrobenius

open private smul_mem_ideal_pow smul_eq_self_of_smul_sub_mem_sq_of_pow_eq_one from AnabelianGeometry.ProPGrothendieckConjecture.MeasureValuedCocycles.Places.Part06
noncomputable section
namespace ProPGrothendieck.KummerCharacters₂.E
open NumberField ProPGrothendieck.MeasureValuedCocycles
open scoped Pointwise
section
variable {p : ℕ} [hp : Fact p.Prime] {K Ω : Type} [Field K] [NumberField K] [Field Ω] [Algebra K Ω] [IsAlgClosure K Ω] {q : Ideal (𝓞 Ω)}
theorem cyclotomic_frobenius_eq_absNorm₂ (hq : q.IsMaximal) (hpq : (p : 𝓞 Ω) ∉ q) {h : Ω ≃ₐ[K] Ω} (hh : IsFrobeniusElementAt h q) :
    (cy p K Ω h : ℤ_[p]) = (Ideal.absNorm (q.comap (algebraMap (𝓞 K) (𝓞 Ω))) : ℕ) := by
  have : IsAlgClosed Ω := IsAlgClosure.isAlgClosed K
  have : CharZero Ω := charZero_of_injective_algebraMap (algebraMap K Ω).injective
  refine PadicInt.ext_of_toZModPow.1 fun n => ?_
  have : NeZero (p ^ n) := ⟨pow_ne_zero _ hp.out.ne_zero⟩
  obtain ⟨z, hz⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot Ω (p ^ n)
  have a := cyclotomicCharacter.spec p (MulSemiringAction.toRingAut (Ω ≃ₐ[K] Ω) Ω h) z hz.pow_eq_one
  have b := frobenius_rootOfUnity_eq_pow_absNorm hq hh this.ne (fun H => hpq (hq.isPrime.mem_of_pow_mem n (by simpa using H))) hz.pow_eq_one
  apply ZMod.val_injective
  refine hz.pow_inj (ZMod.val_lt _) (ZMod.val_lt _) ?_
  rw [map_natCast, ZMod.val_natCast, ← pow_eq_pow_mod _ hz.pow_eq_one]
  exact a.symm.trans b
end
end ProPGrothendieck.KummerCharacters₂.E
