import AnabelianGeometry.Foundations.MagnusRankThree.SymbolExistence.BinomialLemmas
import AnabelianGeometry.Foundations.MagnusExpansion.SurfaceMagnusMap

namespace PadicSections
namespace MagnusRankThree

open PadicSections.MagnusFiltration

namespace WordRingCharacter

variable {p : ℕ}

noncomputable def chi (g w n : ℕ) {A : Type} [CommRing A] (hn : (p : A) ^ n = 0) (hw : 1 ≤ w)
    (z : SL g → A) : SurfaceWordRing p g w n →+* A :=
  SurfaceWordRingMaps.sqLift p g w n (fun i => (p : A) ^ w * z i)
    (fun k e he => by
      have e1 : (e.map fun i => (p : A) ^ w * z i).prod =
          (p : A) ^ (w * e.length) * (e.map z).prod := by
        rw [List.prod_map_mul, List.map_const', List.prod_replicate, ← pow_mul]
      rw [e1, ← mul_assoc, ← pow_add, SquareZeroPowers.pow_zero_of hn _ he, zero_mul])
    (by
      have hs : ∀ c : SL g, (1 + (p : A) ^ w * z c) * truncatedInvOneAdd n ((p : A) ^ w * z c) = 1 := fun c =>
        SurfaceWeightFiltration.truncatedInvOneAdd_mul n _ (by
          rw [mul_pow, ← pow_mul, SquareZeroPowers.pow_zero_of hn _ (by nlinarith), zero_mul])
      unfold SurfaceWordRingMaps.SatisfiesSurfaceRelator
      apply List.prod_eq_one
      intro u hu
      rw [List.mem_ofFn] at hu
      obtain ⟨i, rfl⟩ := hu
      dsimp only
      calc _ = ((1 + (p : A) ^ w * z (i, true)) * truncatedInvOneAdd n ((p : A) ^ w * z (i, true))) *
            ((1 + (p : A) ^ w * z (i, false)) * truncatedInvOneAdd n ((p : A) ^ w * z (i, false))) := by ring
        _ = 1 := by rw [hs, hs, one_mul])

variable [Fact p.Prime]

theorem ab_one {g : ℕ} {F : Type} [Group F] (ab : F → (SL g → ℤ_[p]))
    (hadd : ∀ a b, ab (a * b) = ab a + ab b) : ab 1 = 0 := by
  have h := hadd 1 1
  rw [one_mul] at h
  linear_combination -h

noncomputable def uu (hp3 : 3 ≤ p) {A : Type} [CommRing A] {w n : ℕ} (hn : (p : A) ^ n = 0)
    (hw : 1 ≤ w) (y : A) : Aˣ where
  val := 1 + (p : A) ^ w * y
  inv := (1 + (p : A) ^ w * y) ^ (p ^ n - 1)
  val_inv := by
    rw [← pow_succ', Nat.sub_add_cancel (Nat.one_le_pow _ _ (Fact.out : p.Prime).pos)]
    exact SquareZeroPowers.pow_one_eq Fact.out hp3 hw hn y
  inv_val := by
    rw [← pow_succ, Nat.sub_add_cancel (Nat.one_le_pow _ _ (Fact.out : p.Prime).pos)]
    exact SquareZeroPowers.pow_one_eq Fact.out hp3 hw hn y

theorem val_oneAddPowMulUnit (hp3 : 3 ≤ p) {A : Type} [CommRing A] {w n : ℕ} (hn : (p : A) ^ n = 0)
    (hw : 1 ≤ w) (y : A) : ((uu hp3 hn hw y : Aˣ) : A) = 1 + (p : A) ^ w * y := rfl

theorem oneAddPowMulUnit_pow_prime_pow (hp3 : 3 ≤ p) {A : Type} [CommRing A] {w n : ℕ} (hn : (p : A) ^ n = 0)
    (hw : 1 ≤ w) (y : A) : uu hp3 hn hw y ^ (p ^ n) = 1 :=
  Units.ext (by rw [Units.val_pow_eq_pow_val, val_oneAddPowMulUnit, Units.val_one]; exact SquareZeroPowers.pow_one_eq Fact.out hp3 hw hn y)

noncomputable def beta (hp3 : 3 ≤ p) {g : ℕ} {A : Type} [CommRing A] {w n : ℕ}
    (hn : (p : A) ^ n = 0) (hw : 1 ≤ w) (z : SL g → A) {F : Type} [Group F]
    (ab : F → (SL g → ℤ_[p])) (hadd : ∀ a b, ab (a * b) = ab a + ab b) : F →* Aˣ where
  toFun f := ∏ i, uu hp3 hn hw (z i) ^ (PadicInt.toZModPow n (ab f i)).val
  map_one' := by simp [ab_one ab hadd]
  map_mul' a b := by
    haveI : NeZero (p ^ n) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [hadd, Pi.add_apply, map_add, ZMod.val_add, ← pow_eq_pow_mod _ (oneAddPowMulUnit_pow_prime_pow hp3 hn hw (z i)),
      pow_add]

end WordRingCharacter
end MagnusRankThree
end PadicSections
