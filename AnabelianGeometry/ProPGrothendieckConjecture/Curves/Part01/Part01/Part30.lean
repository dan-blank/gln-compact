import AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part01.Part01.Part29
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.ZariskiDensity.HyperellipticTower

noncomputable section
namespace ProPGrothendieck.CurveTowers.A.P
open IntermediateField ProPGrothendieck.CurveTowers.F ProPGrothendieck.CurveTowers.G
open ProPGrothendieck.CurveTowers.O (eq_Z)
open AbsoluteGrothendieck.L0 (Qb)
open scoped Pointwise
variable {p : ℕ} [hp : Fact p.Prime] {Y : Su p} {T : BranchedGaloisCover (Qb p) Y.Q} {v : AbsoluteValue T.KK ℝ} {D : Derivation (Qb p) T.KK T.KK} {x : T.KK}
variable {X : CurveTowers.S.CharPTower p} {A : Subring T.KK} {r : A →+* X.E} {ρ : Y.Q →* X.F} (h : p0B T v D x X A r ρ)
  {n : ℕ} {S : CuspidalExtension.ProPSurfaceGroup p 1 (n + 1) Y.Q} {V : Fin (n + 1) → ValuationSubring T.KK} {C : Fin (n + 1) → ValuationSubring X.E} {ζ : ℕ → Qb p} {O : OpenSubgroup Y.Q} {y : T.KK}
variable (S V C ζ) in
structure p0C : Prop where
  kv : ∀ i d, Kv (T.af d) (V i) ↔ d ∈ Set.range (S.c i)
  br : ∀ V' d, IsPlaceTrivialOnConstants (Qb p) V' → d ≠ 1 → Kv (T.af d) V' → ∃ i q, ∀ a, T.af q a ∈ V' ↔ a ∈ V i
  u : ∀ i, p0U h (V i) (C i)
  ds : H.PlacesInDistinctOrbits X ⊤ C
  cu : ∀ i q, cu S i q ∈ DistinguishedElements T v
  ze : ∀ m, IsPrimitiveRoot (ζ m) (p ^ m) ∧ ζ (m + 1) ^ p = ζ m
theorem dlog_pow_eq_mul_dlog (y0 : y ≠ 0) (m : ℕ) : D (y ^ m) / y ^ m = m * D y / y := by
  cases m with
  | zero => simp
  | succ m => rw [D.leibniz_pow, smul_eq_mul, nsmul_eq_mul, Nat.add_sub_cancel, pow_succ]; field_simp
theorem kummer_pow_mem_fixedField_and_fixed {e : O.toSubgroup →* Multiplicative ℤ_[p]} {m : ℕ} (z : IsPrimitiveRoot (ζ m) (p ^ m)) (k : Km T ζ e m y) : y ^ p ^ m ∈ fx (Qb p) T.af O ∧ ∀ d, e d = 1 → T.af d y = y :=
  ⟨(tower_mem_fixedField_iff T _ _).2 fun d o => by rw [map_pow, k.2 ⟨d, o⟩, smul_pow, pow_right_comm, z.pow_eq_one, one_pow, one_smul], fun d o => by rw [k.2, o, pow_appr_eq_pow_of_toZModPow_eq (a := 0) z.pow_eq_one (by simp), pow_zero, one_smul]⟩
theorem primitiveRoot_pow_smul_eq_iff {ξ : Qb p} (z : IsPrimitiveRoot ξ p) (y0 : y ≠ 0) {a b : ℕ} : ξ ^ a • y = ξ ^ b • y ↔ (a : ZMod p) = b := by
  rw [(smul_left_injective _ y0).eq_iff, (z.isOfFinOrder hp.out.ne_zero).pow_eq_pow_iff_modEq, ← z.eq_orderOf, ZMod.natCast_eq_natCast_iff]
theorem p0_ap (z : ℤ_[p]) : (z.appr 1 : ZMod p) = PadicInt.toZMod z := by
  have := z.appr_spec 1
  rw [pow_one, ← PadicInt.maximalIdeal_eq_span_p, ← PadicInt.ker_toZMod, RingHom.mem_ker, map_sub, map_natCast, sub_eq_zero] at this
  exact this.symm
theorem p0_k1 {e : O.toSubgroup →* Multiplicative ℤ_[p]} (z : IsPrimitiveRoot (ζ 1) (p ^ 1)) (k : Km T ζ e 1 y) (d : O.toSubgroup) : T.af d y ≠ y ↔ IsUnit (e d).toAdd := by
  rw [pow_one] at z
  have := primitiveRoot_pow_smul_eq_iff z k.1 (a := (e d).toAdd.appr 1) (b := 0)
  rw [pow_zero, one_smul] at this
  rw [k.2, Ne, this, p0_ap, Nat.cast_zero, ← RingHom.mem_ker, PadicInt.ker_toZMod, IsLocalRing.notMem_maximalIdeal]
variable {h} (c : p0C h S V C ζ)
include c
variable (ku : OrdinaryKummerFormExists) (o : DistinguishedElements T v ⊆ O)
include ku o
variable (rc : ClassesWithTwoPoles)
include rc
end ProPGrothendieck.CurveTowers.A.P
