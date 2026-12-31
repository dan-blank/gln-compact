import Mathlib
import AnabelianGeometry.Foundations.CurvesGoodReduction.WeilPairing.CompatibleLevels
import AnabelianGeometry.Foundations.CurvesGoodReduction.TateModule.EndomorphismMatrices
import AnabelianGeometry.Foundations.FinitenessOfRationalPoints.ArithmeticStage.PrimitiveModuleWeilPairing

namespace PadicSections
namespace V

open B Matrix

section D1

variable {ι R : Type} [Fintype ι] [DecidableEq ι] [CommRing R]

omit [DecidableEq ι] in
theorem weil_mulVec_dotProduct_mulVec_mulVec (A Bz : Matrix ι ι R) (v y : ι → R) :
    (A *ᵥ v) ⬝ᵥ (Bz *ᵥ (A *ᵥ y)) = v ⬝ᵥ ((Aᵀ * Bz * A) *ᵥ y) := by
  rw [Matrix.mulVec_mulVec, ← Matrix.vecMul_transpose, ← Matrix.dotProduct_mulVec,
    Matrix.mulVec_mulVec, Matrix.mul_assoc]

theorem weil_transpose_mul_mul_eq_smul_of_dotProduct (A Bz : Matrix ι ι R) (c : R)
    (h : ∀ v w, (A *ᵥ v) ⬝ᵥ (Bz *ᵥ (A *ᵥ w)) = c * (v ⬝ᵥ (Bz *ᵥ w))) :
    Aᵀ * Bz * A = c • Bz := by
  ext i j
  have h1 := h (Pi.single i 1) (Pi.single j 1)
  rw [weil_mulVec_dotProduct_mulVec_mulVec] at h1
  simpa [Matrix.mulVec_single, dotProduct, Pi.single_apply] using h1

end D1

section D2

variable {K F : Type} [Field K] [Field F] [Algebra K F] {p : ℕ} [hp : Fact p.Prime] {ι : Type}
  [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
theorem weilPairing_matrix_galois_equivariant (φ : TateMod K F p ≃+ (ι → ℤ_[p]))
    (e : ℕ → PicardZero K F → PicardZero K F → K) (hP : ∀ n, WeilPairingProperties₂ (p ^ n) (e n)) (ζ : ℕ → K)
    (hζ : ∀ n, IsPrimitiveRoot (ζ n) (p ^ n)) (Bz : Matrix ι ι ℤ_[p])
    (hB : ∀ (x y : TateMod K F p) (n : ℕ), ∃ r : ℕ,
      ((r : ℤ_[p]) - φ x ⬝ᵥ (Bz *ᵥ φ y)) ∈ Ideal.span {(p : ℤ_[p]) ^ n} ∧
        e n (x.1 n) (y.1 n) = ζ n ^ r)
    (s : ConstantPreservingAut₃ K F) (τ : K ≃+* K) (hs : ActsOnConstantsBy s τ) (M : Matrix ι ι ℤ_[p])
    (hM : ActsBy p φ s M) (c : ℤ_[p])
    (hc : ∀ n, ∃ cn : ℕ, ((cn : ℤ_[p]) - c) ∈ Ideal.span {(p : ℤ_[p]) ^ n} ∧ τ (ζ n) = ζ n ^ cn)
    (v w : ι → ℤ_[p]) : (M *ᵥ v) ⬝ᵥ (Bz *ᵥ (M *ᵥ w)) = c * (v ⬝ᵥ (Bz *ᵥ w)) := by
  obtain ⟨x, rfl⟩ := φ.surjective v
  obtain ⟨y, rfl⟩ := φ.surjective w
  rw [← hM x, ← hM y]
  apply padicInt_eq_of_forall_toZModPow_eq
  intro n
  obtain ⟨r1, hr1, he1⟩ := hB (TateMod.push p s x) (TateMod.push p s y) n
  obtain ⟨r0, hr0, he0⟩ := hB x y n
  obtain ⟨cn, hcn, hτ⟩ := hc n
  have key : ζ n ^ r1 = ζ n ^ (cn * r0) := by
    rw [← he1, tateMod_push_apply, tateMod_push_apply,
      (hP n).2.2.2 placeDegreeAutInvariant_holds s τ hs _ _ (weil_torsion_tateMod_pow_nsmul_level_eq_zero x n) (weil_torsion_tateMod_pow_nsmul_level_eq_zero y n),
      he0, map_pow, hτ, ← pow_mul]
  have k2 := (primitiveRoot_pow_eq_pow_iff_zmod₂ (pow_pos hp.out.pos n) (hζ n) _ _).1 key
  rw [mem_span_pow_iff_toZModPow_eq_zero, map_sub, map_natCast, sub_eq_zero] at hr1 hr0 hcn
  rw [← hr1, map_mul, ← hr0, ← hcn, k2, Nat.cast_mul]

end D2

end V
end PadicSections
