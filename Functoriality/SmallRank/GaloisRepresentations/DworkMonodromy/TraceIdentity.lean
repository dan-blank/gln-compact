import Functoriality.SmallRank.GaloisRepresentations.DworkMonodromy.CharactersOnTheLine
import Functoriality.SmallRank.GaloisRepresentations.Patching.MinimalLifting
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing Polynomial IntermediateField

noncomputable section
namespace DworkFamily.M.MonodromyTraceIdentity

theorem mem_Gal_cyc {N : ℕ} {σ : G} (h : ∀ z : Qb, z ^ N = 1 → σ z = z) : σ ∈ Gal (cyc N) := by
  have := (forall_mem_adjoin_smul_eq_self_iff ℚ (S := {z : Qb | z ^ N = 1}) σ).2 (fun z hz => h z hz)
  exact (IntermediateField.mem_fixingSubgroup_iff _ _).2 this

theorem pow_val {N : ℕ} (hN : 0 < N) {z : Qb} (hz : z ^ N = 1) (m : ℕ) : z ^ ((m : ZMod N)).val = z ^ m := by
  haveI : NeZero N := ⟨hN.ne'⟩
  rw [ZMod.val_natCast, ← pow_eq_pow_mod m hz]

theorem exists_pow_act {N : ℕ} (hN : 0 < N) (a : G) : ∃ r : ℕ, ∀ z : Qb, z ^ N = 1 → a z = z ^ r := by
  haveI : NeZero N := ⟨hN.ne'⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot Qb N
  have h1 : (a ζ) ^ N = 1 := by rw [← map_pow, hζ.pow_eq_one, map_one]
  obtain ⟨r, -, hr⟩ := hζ.eq_pow_of_pow_eq_one h1
  refine ⟨r, fun z hz => ?_⟩
  obtain ⟨k, -, rfl⟩ := hζ.eq_pow_of_pow_eq_one hz
  rw [map_pow, ← hr, ← pow_mul, ← pow_mul, mul_comm]

theorem exists_tau {N u : ℕ} (hN : 0 < N) (hu : Nat.Coprime u N) :
    ∃ τ : G, ∀ z : Qb, z ^ N = 1 → τ z = z ^ u := by
  haveI : NeZero N := ⟨hN.ne'⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot Qb N
  have h1 := hζ.pow_of_coprime u hu
  have h2 : minpoly ℚ ζ = minpoly ℚ (ζ ^ u) := by
    rw [← Polynomial.cyclotomic_eq_minpoly_rat hζ hN, ← Polynomial.cyclotomic_eq_minpoly_rat h1 hN]
  have h3 : IsConjRoot ℚ ζ (ζ ^ u) := h2
  obtain ⟨τ, hτ⟩ := (isConjRoot_iff_exists_algEquiv).1 h3.symm
  refine ⟨τ, fun z hz => ?_⟩
  obtain ⟨k, -, rfl⟩ := hζ.eq_pow_of_pow_eq_one hz
  rw [map_pow, hτ, ← pow_mul, ← pow_mul, mul_comm]

end DworkFamily.M.MonodromyTraceIdentity
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing Polynomial IntermediateField

noncomputable section
namespace DworkFamily.M.MonodromyTraceIdentity

theorem Dgl_mul_apply' {n : ℕ} {k : Type} [Field k] {g h : GL (Fin n) k} (hh : IsDiagonalGL h) (i l : Fin n) :
    (g * h).val i l = g.val i l * h.val l l := by
  show (g.val * h.val) i l = _
  rw [Matrix.mul_apply, Finset.sum_eq_single l (fun b _ hb => by rw [hh b l hb, mul_zero]) (by simp)]

theorem eps_conj {p : ℕ} [Fact p.Prime] (τ g : G) : eps p (τ⁻¹ * g * τ) = eps p g := by
  unfold eps
  have h : (τ⁻¹ * g * τ).toRingEquiv = (τ.toRingEquiv)⁻¹ * g.toRingEquiv * τ.toRingEquiv := rfl
  rw [h, map_mul, map_mul, map_inv, mul_comm _ (cyclotomicCharacter Qb p g.toRingEquiv),
    inv_mul_cancel_right]

end DworkFamily.M.MonodromyTraceIdentity
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing Polynomial IntermediateField

noncomputable section
namespace DworkFamily.M

namespace MonodromyTraceIdentity

theorem pow_val' {M : Type} [Monoid M] {m : ℕ} [NeZero m] {x : M} (hx : x ^ m = 1) (a : ℕ) :
    x ^ ((a : ZMod m)).val = x ^ a := by
  rw [ZMod.val_natCast, ← pow_eq_pow_mod a hx]

theorem coe_rootReductionUnit_inv_pow {p : ℕ} [Fact p.Prime] (j : Qb →+* Ql p) {m : ℕ} (hm : 0 < m) {w : Qb} (hw : w ^ m = 1) (k : ℕ) :
    ((iu j w⁻¹ ^ k : (kl p)ˣ) : kl p) = io j w ^ ((-(k : ZMod m)).val) := by
  haveI : NeZero m := ⟨hm.ne'⟩
  have hx : io j w ^ m = 1 := by rw [← rootReduction_pow j hm hw, hw, rootReduction_one]
  have hw0 : w ≠ 0 := fun h => by
    rw [h, zero_pow hm.ne'] at hw; exact zero_ne_one hw
  have hinv : w⁻¹ = w ^ (m - 1) := by
    refine (eq_inv_of_mul_eq_one_left ?_).symm
    rw [← pow_succ, Nat.sub_add_cancel hm, hw]
  have hiw : (w⁻¹) ^ m = 1 := by rw [inv_pow, hw, inv_one]
  have hcast : -(k : ZMod m) = (((m - 1) * k : ℕ) : ZMod m) := by
    rw [Nat.cast_mul, Nat.cast_sub hm, ZMod.natCast_self]
    simp
  rw [Units.val_pow_eq_pow_val, coe_rootReductionUnit j hm hiw, hinv, rootReduction_pow j hm hw, ← pow_mul, hcast, pow_val' hx]

end MonodromyTraceIdentity

end DworkFamily.M
end
end
