import Functoriality.SmallRank.GaloisRepresentations.DworkMonodromy.Statement
import Functoriality.SmallRank.EllipticCurves.TwistedModularCurve.NodalReduction
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing Polynomial

noncomputable section
namespace DworkFamily.M.MonodromyDecompositionGroup

lemma constant_eq_algebraMap (x : Qb) : kc x = algebraMap Qb Kb x := by
  unfold kc
  rw [← Polynomial.algebraMap_eq, ← IsScalarTower.algebraMap_apply]

lemma constant_mul₂ (x y : Qb) : kc (x * y) = kc x * kc y := by simp [constant_eq_algebraMap]
lemma constant_one₂ : kc 1 = 1 := by simp [constant_eq_algebraMap]
lemma constant_pow (x : Qb) (m : ℕ) : kc (x ^ m) = kc x ^ m := by simp [constant_eq_algebraMap]
lemma mul_ap (g h : GK) (x : Kb) : (g * h) x = g (h x) := rfl
lemma ap_inv (g : GK) (x : Kb) : g (g⁻¹ x) = x := g.apply_symm_apply x
lemma inv_ap (g : GK) (x : Kb) : g⁻¹ (g x) = x := g.symm_apply_apply x

lemma algebraMap_polynomial_mem_subring₂ (S : Subring Kb) (hc : ∀ c, kc c ∈ S) (ht : tt ∈ S) (q : Qb[X]) :
    algebraMap Qb[X] Kb q ∈ S := by
  induction q using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add]; exact S.add_mem hp hq
  | monomial m a =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow]
    exact S.mul_mem (hc a) (S.pow_mem ht m)

section zmod
variable {N n u : ℕ}

lemma pow_val {z : Qb} (hz : z ^ N = 1) (a b : ZMod N) (hN : 0 < N) :
    z ^ (a * b).val = (z ^ a.val) ^ b.val := by
  haveI : NeZero N := ⟨hN.ne'⟩
  rw [ZMod.val_mul, ← pow_eq_pow_mod _ hz, pow_mul]

lemma u_pow (P : Par N n u) : (u : ZMod N) ^ n = 1 := by
  have := pow_orderOf_eq_one (u : ZMod N)
  rwa [P.ord] at this

lemma memPowersMod_one₄ (P : Par N n u) : MemPowersMod N n u 1 := ⟨0, P.np.pos, by simp⟩

lemma memPowersMod_mul₄ (P : Par N n u) {a b : ZMod N} (ha : MemPowersMod N n u a) (hb : MemPowersMod N n u b) :
    MemPowersMod N n u (a * b) := by
  obtain ⟨i, -, rfl⟩ := ha
  obtain ⟨j, -, rfl⟩ := hb
  refine ⟨(i + j) % n, Nat.mod_lt _ P.np.pos, ?_⟩
  rw [← pow_add, ← P.ord, pow_mod_orderOf]

lemma exists_memPowersMod_inv (P : Par N n u) {a : ZMod N} (ha : MemPowersMod N n u a) :
    ∃ b, MemPowersMod N n u b ∧ a * b = 1 := by
  obtain ⟨i, hi, rfl⟩ := ha
  refine ⟨(u : ZMod N) ^ (n - i), ⟨(n - i) % n, Nat.mod_lt _ P.np.pos, ?_⟩, ?_⟩
  · rw [← P.ord, pow_mod_orderOf]
  · rw [← pow_add, Nat.add_sub_cancel' hi.le, u_pow P]

lemma actsOnRootsOfUnityByPow_one₂ (P : Par N n u) : ActsOnRootsOfUnityByPow N 1 1 := fun z _ => by
  haveI : Fact (1 < N) := ⟨by have := P.three; omega⟩
  rw [ZMod.val_one, pow_one]; rfl

lemma actsOnRootsOfUnityByPow_mul (P : Par N n u) {σ τ : G} {a b : ZMod N} (h : ActsOnRootsOfUnityByPow N σ a) (k : ActsOnRootsOfUnityByPow N τ b) :
    ActsOnRootsOfUnityByPow N (σ * τ) (a * b) := fun z hz => by
  have : 0 < N := by have := P.three; omega
  show σ (τ z) = _
  rw [k z hz, map_pow, h z hz, pow_val hz a b this]

lemma actsOnRootsOfUnityByPow_inv₂ (P : Par N n u) {σ : G} {a b : ZMod N} (h : ActsOnRootsOfUnityByPow N σ a) (hb : a * b = 1) :
    ActsOnRootsOfUnityByPow N σ⁻¹ b := fun z hz => by
  have h0 : 0 < N := by have := P.three; omega
  have h1 : z ^ (1 : ZMod N).val = z := (actsOnRootsOfUnityByPow_one₂ P z hz).symm
  apply σ.injective
  have e : σ (σ⁻¹ z) = z := σ.apply_symm_apply z
  rw [e, map_pow, h z hz, ← pow_val hz a b h0, hb, h1]

variable (N n u) in
def G0 (P : Par N n u) : Subgroup GK where
  carrier := {g | ScalesParameterByRootOfUnity N n u g}
  one_mem' := ⟨1, 1, 1, fun _ => rfl, memPowersMod_one₄ P, actsOnRootsOfUnityByPow_one₂ P, one_pow _, by rw [constant_one₂, one_mul]; rfl⟩
  mul_mem' := by
    rintro g h ⟨σ, a, z, hσ, ha, hO, hz, ht⟩ ⟨σ', a', z', hσ', ha', hO', hz', ht'⟩
    refine ⟨σ * σ', a * a', σ z' * z, fun x => ?_, memPowersMod_mul₄ P ha ha', actsOnRootsOfUnityByPow_mul P hO hO', ?_, ?_⟩
    · rw [mul_ap, hσ', hσ]; rfl
    · rw [mul_pow, ← map_pow, hz', hz, map_one, one_mul]
    · rw [mul_ap, ht', map_mul, ht, hσ, constant_mul₂, mul_assoc]
  inv_mem' := by
    rintro g ⟨σ, a, z, hσ, ha, hO, hz, ht⟩
    obtain ⟨b, hb, hab⟩ := exists_memPowersMod_inv P ha
    have hz0 : z ≠ 0 := by
      rintro rfl
      have : 0 < N := by have := P.three; omega
      simp [this.ne'] at hz
    have ho : Over g⁻¹ σ⁻¹ := fun x => by
      have e : σ (σ⁻¹ x) = x := σ.apply_symm_apply x
      conv_lhs => rw [← e, ← hσ]
      exact inv_ap g _
    refine ⟨σ⁻¹, b, σ⁻¹ z⁻¹, ho, hb, actsOnRootsOfUnityByPow_inv₂ P hO hab, ?_, ?_⟩
    · rw [← map_pow, inv_pow, hz, inv_one, map_one]
    · have e : σ (σ⁻¹ z⁻¹) = z⁻¹ := σ.apply_symm_apply _
      apply g.injective
      rw [ap_inv, map_mul, hσ, e, ht, ← mul_assoc, ← constant_mul₂, inv_mul_cancel₀ hz0, constant_one₂, one_mul]

variable (N n u) in
def DworkGeometricSubgroup₂ (P : Par N n u) : Subgroup (G0 N n u P) where
  carrier := {g | Geo g.1}
  one_mem' := ⟨fun _ => rfl, rfl⟩
  mul_mem' := by
    rintro g h ⟨h1, h2⟩ ⟨h3, h4⟩
    refine ⟨fun x => ?_, ?_⟩
    · show g.1 (h.1 _) = _
      rw [h3, h1]; rfl
    · show g.1 (h.1 _) = _
      rw [h4, h2]
  inv_mem' := by
    rintro g ⟨h1, h2⟩
    refine ⟨fun x => ?_, ?_⟩
    · show g.1⁻¹ _ = _
      have : g.1 (kc x) = kc x := h1 x
      conv_lhs => rw [← this]
      exact inv_ap _ _
    · show g.1⁻¹ _ = _
      conv_lhs => rw [← h2]
      exact inv_ap _ _

instance ge_normal (P : Par N n u) : (DworkGeometricSubgroup₂ N n u P).Normal := ⟨by
  rintro h ⟨h1, h2⟩ g
  obtain ⟨σ, a, z, hσ, -, -, -, ht⟩ := g.2
  obtain ⟨σ', a', z', hσ', -, -, -, ht'⟩ := (g⁻¹).2
  have hv : ∀ x, g.1 (g⁻¹.1 x) = x := fun x => ap_inv g.1 x
  have ho : ∀ x, (h.1 (kc x)) = kc x := h1
  refine ⟨fun x => ?_, ?_⟩
  · show g.1 (h.1 (g⁻¹.1 _)) = _
    rw [hσ', ho, ← hσ', hv]; rfl
  · show g.1 (h.1 (g⁻¹.1 _)) = _
    rw [ht', map_mul, ho, h2, ← ht', hv]⟩

variable {p : ℕ} [Fact p.Prime] {j : Qb →+* Ql p} {J : Jac p j}

end zmod
end DworkFamily.M.MonodromyDecompositionGroup
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing Polynomial

noncomputable section
namespace DworkFamily.M.MonodromyDecompositionGroup

variable {N n u : ℕ}

def PowerParameterSubfield (N : ℕ) : Subfield Kb := Subfield.closure {tt ^ N}

lemma alg (hN : 0 < N) : Algebra.IsAlgebraic (PowerParameterSubfield N) Kb := by
  set L := PowerParameterSubfield N with hL
  let A := algebraicClosure L Kb
  have hwL : tt ^ N ∈ L := Subfield.subset_closure rfl
  have ht : tt ∈ A := by
    rw [mem_algebraicClosure_iff']
    apply IsIntegral.of_pow hN
    have : tt ^ N = algebraMap L Kb ⟨tt ^ N, hwL⟩ := rfl
    rw [this]
    exact isIntegral_algebraMap
  have hc : ∀ c, kc c ∈ A := fun c => by
    rw [mem_algebraicClosure_iff', constant_eq_algebraMap]
    have h1 : IsIntegral ℚ c := Algebra.IsIntegral.isIntegral c
    have h2 : IsIntegral ℚ (algebraMap Qb Kb c) := h1.map (IsScalarTower.toAlgHom ℚ Qb Kb)
    exact h2.tower_top
  have hF : ∀ y : FractionRing Qb[X], algebraMap (FractionRing Qb[X]) Kb y ∈ A := fun y => by
    obtain ⟨a, b, -, rfl⟩ := IsFractionRing.div_surjective (A := Qb[X]) y
    rw [map_div₀, ← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply]
    exact div_mem (algebraMap_polynomial_mem_subring₂ A.toSubring hc ht a) (algebraMap_polynomial_mem_subring₂ A.toSubring hc ht b)
  let f : FractionRing Qb[X] →+* A := (algebraMap (FractionRing Qb[X]) Kb).codRestrict A.toSubring hF
  have hA : Algebra.IsAlgebraic A Kb := ⟨fun x => by
    obtain ⟨p, hp, h0⟩ := Algebra.IsAlgebraic.isAlgebraic (R := FractionRing Qb[X]) x
    refine ⟨p.map f, (Polynomial.map_ne_zero_iff f.injective).2 hp, ?_⟩
    rw [aeval_def, eval₂_map]
    exact h0⟩
  exact Algebra.IsAlgebraic.trans L A Kb

variable {p : ℕ} [Fact p.Prime] {j : Qb →+* Ql p} {J : Jac p j}

end DworkFamily.M.MonodromyDecompositionGroup
end
end
section

open scoped Matrix Pointwise Classical commutatorElement
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing Polynomial

noncomputable section
namespace DworkFamily.M.MonodromyDecompositionGroup

variable {N n u : ℕ}

lemma sum_shift (f : ℕ → Qb) (n : ℕ) (hf : ∀ m, f (m + n) = f m) (i : ℕ) :
    ∑ j ∈ Finset.range n, f (i + j) = ∑ j ∈ Finset.range n, f j := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [← ih]
    have h1 := Finset.sum_range_succ (fun j => f (i + j)) n
    have h2 := Finset.sum_range_succ' (fun j => f (i + j)) n
    simp only [add_zero] at h2
    have h3 : f (i + n) = f i := hf i
    rw [h3, h2] at h1
    have h4 := add_right_cancel h1
    rw [← h4]
    exact Finset.sum_congr rfl fun j _ => by congr 1; omega

variable {p : ℕ} [Fact p.Prime] {j : Qb →+* Ql p} {J : Jac p j}

lemma ex_prim (hN : 0 < N) : ∃ ζ : Qb, IsPrimitiveRoot ζ N := by
  haveI : NeZero N := ⟨hN.ne'⟩
  haveI : NeZero (N : Qb) := ⟨by exact_mod_cast hN.ne'⟩
  exact HasEnoughRootsOfUnity.exists_primitiveRoot Qb N

end DworkFamily.M.MonodromyDecompositionGroup
end
end
