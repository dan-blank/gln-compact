import Mathlib
import AnabelianGeometry.Foundations.FundamentalGroups.ChainFixers.Defs
import AnabelianGeometry.Foundations.Curves.KummerChains.Statement

noncomputable section

namespace PadicSections
namespace G
namespace ChainFixerKummerCharacters

open MoebiusChainField ChainFixerTower GenusZeroSpecialisation HR

section Pw

variable {M : Type} [CommRing M] [IsDomain M] {ζ : M} {l : ℕ} [NeZero l]

theorem primitiveRoot_pow_val_inj₂ (h : IsPrimitiveRoot ζ l) {e e' : ZMod l} (he : ζ ^ e.val = ζ ^ e'.val) : e = e' :=
  ZMod.val_injective _ (h.pow_inj (ZMod.val_lt e) (ZMod.val_lt e') he)

theorem primitiveRoot_pow_mod (h : IsPrimitiveRoot ζ l) (i : ℕ) : ζ ^ (i % l) = ζ ^ i := by
  conv_rhs => rw [← Nat.mod_add_div i l, pow_add, pow_mul, h.pow_eq_one, one_pow, mul_one]

theorem primitiveRoot_pow_val_natCast₂ (h : IsPrimitiveRoot ζ l) (i : ℕ) : ζ ^ ((i : ZMod l).val) = ζ ^ i := by
  rw [ZMod.val_natCast, primitiveRoot_pow_mod h]

theorem primitiveRoot_pow_val_add₇ (h : IsPrimitiveRoot ζ l) (e e' : ZMod l) :
    ζ ^ (e + e').val = ζ ^ e.val * ζ ^ e'.val := by
  rw [← pow_add, ZMod.val_add, primitiveRoot_pow_mod h]

end Pw

variable {k : Type} [Field k]

theorem cM_prim {l n : ℕ} {a : Fin n → Option k} {ze : k} (hze : IsPrimitiveRoot ze l) :
    IsPrimitiveRoot (cM l a ze) l :=
  hze.map_of_injective (f := (algebraMap (RatFunc k) (MarkedLineTower l a)).comp (algebraMap k (RatFunc k)))
    (RingHom.injective _)

theorem cM_coe {l n : ℕ} {a : Fin n → Option k} (c : k) :
    ((cM l a c : MarkedLineTower l a) : AlgebraicClosure (RatFunc k)) = algebraMap k _ c := by
  rw [IsScalarTower.algebraMap_apply k (RatFunc k) (AlgebraicClosure (RatFunc k))]
  rfl

theorem cM_fix {l n : ℕ} {a : Fin n → Option k} (σ : MarkedLineGaloisGroup l a) (c : k) : σ (cM l a c) = cM l a c :=
  σ.commutes _

theorem kc {l n : ℕ} {a : Fin n → Option k} (hl : l.Prime) {ze : k} (hze : IsPrimitiveRoot ze l)
    (H : Subgroup (MarkedLineGaloisGroup l a)) (w : MarkedLineTower l a) (hw : w ≠ 0) (hH : ∀ x ∈ H, x (w ^ l) = w ^ l) :
    ∃ χ : H →* Multiplicative (ZMod l), ∀ x : H,
      (x : MarkedLineGaloisGroup l a) w = cM l a ze ^ (Multiplicative.toAdd (χ x)).val * w := by
  haveI : NeZero l := ⟨hl.ne_zero⟩
  have hz' := cM_prim (l := l) (a := a) hze
  have hex : ∀ x : H, ∃ e : ZMod l, (x : MarkedLineGaloisGroup l a) w = cM l a ze ^ e.val * w := by
    intro x
    have h1 : ((x : MarkedLineGaloisGroup l a) w / w) ^ l = 1 := by
      rw [div_pow, ← map_pow, hH x x.2, div_self (pow_ne_zero _ hw)]
    obtain ⟨i, -, hi'⟩ := hz'.eq_pow_of_pow_eq_one h1
    refine ⟨i, ?_⟩
    rw [primitiveRoot_pow_val_natCast₂ hz' i, hi', div_mul_cancel₀ _ hw]
  choose e he using hex
  have hmul : ∀ x y : H, e (x * y) = e x + e y := by
    intro x y
    apply primitiveRoot_pow_val_inj₂ hz'
    have h2 : ((x * y : H) : MarkedLineGaloisGroup l a) w = cM l a ze ^ (e x + e y).val * w := by
      rw [Subgroup.coe_mul, AlgEquiv.mul_apply, he y, map_mul, map_pow, cM_fix, he x, primitiveRoot_pow_val_add₇ hz']
      ring
    rw [he (x * y)] at h2
    exact mul_right_cancel₀ hw h2
  have h1 : e 1 = 0 := by
    have := hmul 1 1
    rw [mul_one] at this
    linear_combination -this
  refine ⟨{ toFun := fun x => Multiplicative.ofAdd (e x), map_one' := ?_, map_mul' := ?_ }, ?_⟩
  · rw [h1]; rfl
  · intro x y; rw [hmul]; rfl
  · intro x; exact he x

end ChainFixerKummerCharacters

open MoebiusChainField ChainFixerTower ChainFixerKummerCharacters GenusZeroSpecialisation HR

end G
end PadicSections
