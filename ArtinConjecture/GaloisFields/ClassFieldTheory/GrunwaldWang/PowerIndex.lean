import ArtinConjecture.GaloisFields.ClassFieldTheory.GrunwaldWang.GlobalUnitImage
import Functoriality.SmallRank.ClassFieldTheory.Reciprocity.LocalHerbrandQuotients
import Functoriality.SmallRank.ClassFieldTheory.Reciprocity.HerbrandQuotients
set_option autoImplicit false
noncomputable section
open scoped NumberField Topology Classical

namespace ArtinGaloisProofs.GrunwaldWangClassField
open IsDedekindDomain WeilDeligneTheory

section Local
variable {k : Type} [Field k] [NumberField k] (l : HeightOneSpectrum (𝓞 k)) {p n : ℕ} [hp : Fact p.Prime]

omit hp in
theorem pow_pred_mul (hn : 0 < n) : p ^ n = p ^ (n - 1) * p := by
  rw [← pow_succ]; congr 1; omega

theorem not_pow_mem (hn : 0 < n) {ζ : l.adicCompletion k} (hζ : IsPrimitiveRoot ζ (p ^ n))
    {t : (l.adicCompletion k)ˣ} (ht : t ∉ CompletionPowers l p) : t ^ (p ^ (n - 1)) ∉ CompletionPowers l (p ^ n) := by
  rintro ⟨z, hz⟩
  have hz' : z ^ (p ^ n) = t ^ (p ^ (n - 1)) := hz
  set ω : (l.adicCompletion k)ˣ := t * (z ^ p)⁻¹ with hωdef
  have hω : ω ^ (p ^ (n - 1)) = 1 := by
    have e : p * p ^ (n - 1) = p ^ n := by rw [mul_comm, ← pow_pred_mul hn]
    rw [hωdef, mul_pow, inv_pow, ← pow_mul, e, hz', mul_inv_cancel]
  have hω' : (ω : l.adicCompletion k) ^ (p ^ n) = 1 := by
    rw [pow_pred_mul hn, pow_mul, ← Units.val_pow_eq_pow_val, hω, Units.val_one, one_pow]
  have : NeZero (p ^ n) := ⟨pow_ne_zero _ hp.out.ne_zero⟩
  obtain ⟨i, -, hi⟩ := hζ.eq_pow_of_pow_eq_one hω'
  have hdvd : p ^ n ∣ i * p ^ (n - 1) := hζ.dvd_of_pow_eq_one _ (by
    rw [pow_mul, hi, ← Units.val_pow_eq_pow_val, hω, Units.val_one])
  have hpi : p ∣ i := by
    rw [pow_pred_mul hn, mul_comm (p ^ (n - 1))] at hdvd
    exact Nat.dvd_of_mul_dvd_mul_right (pow_pos hp.out.pos _) hdvd
  obtain ⟨j, rfl⟩ := hpi
  apply ht
  have hζu : IsUnit ζ := hζ.isUnit (pow_ne_zero _ hp.out.ne_zero)
  refine ⟨hζu.unit ^ j * z, Units.ext ?_⟩
  have e1 : t = ω * z ^ p := by rw [hωdef, inv_mul_cancel_right]
  show ((hζu.unit ^ j * z) ^ p : (l.adicCompletion k)ˣ).val = t.val
  rw [e1, mul_pow, ← pow_mul, mul_comm j p, Units.val_mul, Units.val_mul, Units.val_pow_eq_pow_val,
    IsUnit.unit_spec, hi]

omit hp in
theorem index_completionPowers {m : ℕ} (hm0 : 0 < m) {ζ : l.adicCompletion k} (hζ : IsPrimitiveRoot ζ m)
    (hmv : Valued.v ((m : l.adicCompletion k)) = 1) : (CompletionPowers l m).index = m * m := by
  have : CharZero (l.adicCompletion k) := algebraRat.charZero _
  have hne : ((m : l.adicCompletion k)) ≠ 0 := Nat.cast_ne_zero.2 hm0.ne'
  have h := ClassFieldsTheory.locPow ClassFieldsTheory.herbrandQuotientProperties_holds k l m (Units.mk0 _ hne) rfl
  have hod : F.od (Units.mk0 ((m : l.adicCompletion k)) hne) = 0 := F.completion_ord_eq_iff.2 (by simpa using hmv)
  have hcard : Nat.card {z : l.adicCompletion k // z ^ m = 1} = m := by
    calc Nat.card {z : l.adicCompletion k // z ^ m = 1}
        = Nat.card (Polynomial.nthRootsFinset m (1 : l.adicCompletion k)) :=
          Nat.card_congr (Equiv.subtypeEquivRight fun z =>
            (Polynomial.mem_nthRootsFinset hm0 (1 : l.adicCompletion k)).symm)
      _ = (Polynomial.nthRootsFinset m (1 : l.adicCompletion k)).card := Nat.card_eq_finsetCard _
      _ = m := hζ.card_nthRootsFinset
  rw [hod, hcard] at h
  have h' : (powMonoidHom m : (l.adicCompletion k)ˣ →* (l.adicCompletion k)ˣ).range.index = m * m := by
    simpa using h
  exact h'

end Local
end ArtinGaloisProofs.GrunwaldWangClassField
