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

theorem comm_root {N : ℕ} (hN : 0 < N) (a b : G) {z : Qb} (hz : z ^ N = 1) : a (b z) = b (a z) := by
  obtain ⟨r, hr⟩ := exists_pow_act hN a
  obtain ⟨s, hs⟩ := exists_pow_act hN b
  rw [hs z hz, map_pow, hr z hz, hs _ (by rw [← pow_mul, mul_comm, pow_mul, hz, one_pow])]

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

section
variable {N n u : ℕ}

abbrev ab (N n u : ℕ) (b : ZMod N) (i : Fin N) : ZMod N := lab N n u (i.val : ZMod N) + b

end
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

theorem hom_conj {M : Type} [CommGroup M] {H : Subgroup G} {f : G → M}
    (h : ∀ a ∈ H, ∀ b ∈ H, f (a * b) = f a * f b) {δ a : G} (hδ : δ ∈ H) (ha : a ∈ H) :
    f (δ * a * δ⁻¹) = f a := by
  have h1 : f 1 = 1 := by
    have := h 1 H.one_mem 1 H.one_mem
    rw [mul_one] at this
    exact mul_eq_left.1 this.symm
  have h2 : f δ * f δ⁻¹ = 1 := by rw [← h _ hδ _ (inv_mem hδ), mul_inv_cancel, h1]
  rw [h _ (mul_mem hδ ha) _ (inv_mem hδ), h _ hδ _ ha, mul_right_comm, h2, one_mul]

theorem c1_mul {A : Type} [CommRing A] {θ : G → Aˣ} {H : Subgroup G} (h : IsHom H (PolarisedDeformation.c1 θ)) :
    ∀ a ∈ H, ∀ b ∈ H, θ (a * b) = θ a * θ b := fun a ha b hb => by
  have h1 := congrArg (fun m : GL (Fin 1) A => m.val 0 0) (h a ha b hb)
  apply Units.ext
  have h2 : ∀ g, (PolarisedDeformation.c1 θ g).val 0 0 = (θ g : A) := fun g => by simp [PolarisedDeformation.c1, TensorProductLifting.dg]
  have h3 : (PolarisedDeformation.c1 θ a * PolarisedDeformation.c1 θ b).val 0 0 = (θ a : A) * (θ b : A) := by
    show ((PolarisedDeformation.c1 θ a).val * (PolarisedDeformation.c1 θ b).val) 0 0 = _
    rw [Matrix.mul_apply]
    simp [h2]
  simp only [h2, h3] at h1
  simpa using h1

theorem eps_conj {p : ℕ} [Fact p.Prime] (τ g : G) : eps p (τ⁻¹ * g * τ) = eps p g := by
  unfold eps
  have h : (τ⁻¹ * g * τ).toRingEquiv = (τ.toRingEquiv)⁻¹ * g.toRingEquiv * τ.toRingEquiv := rfl
  rw [h, map_mul, map_mul, map_inv, mul_comm _ (cyclotomicCharacter Qb p g.toRingEquiv),
    inv_mul_cancel_right]

section
variable {N n u : ℕ}

theorem tau_pow {τ : G} (hτ : ∀ z : Qb, z ^ N = 1 → τ z = z ^ u) (i : ℕ) :
    ∀ z : Qb, z ^ N = 1 → (τ ^ i) z = z ^ (u ^ i) := by
  induction i with
  | zero => simp
  | succ i ih =>
    intro z hz
    rw [pow_succ]
    show (τ ^ i) (τ z) = _
    rw [hτ z hz, map_pow, ih z hz, ← pow_mul, ← pow_succ]

theorem mem_conj (hN : 0 < N) (a : G) {g : G} (hg : g ∈ Gal (cyc N)) : a * g * a⁻¹ ∈ Gal (cyc N) :=
  mem_Gal_cyc fun z hz => by
    show a (g (a⁻¹ z)) = z
    rw [fix_root hg (by rw [← map_pow, hz, map_one])]
    exact a.apply_symm_apply z

theorem comm_mem (hN : 0 < N) (a b : G) : a * b * a⁻¹ * b⁻¹ ∈ Gal (cyc N) :=
  mem_Gal_cyc fun z hz => by
    have h1 : (b⁻¹ z) ^ N = 1 := by rw [← map_pow, hz, map_one]
    show a (b (a⁻¹ (b⁻¹ z))) = z
    rw [comm_root hN b a⁻¹ (z := b⁻¹ z) h1]
    have h2 : b (b⁻¹ z) = z := b.apply_symm_apply z
    rw [h2]
    exact a.apply_symm_apply z

end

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

theorem trace_red {n p : ℕ} [Fact p.Prime] (ρ : GL (Fin n) (Ol p)) :
    rs p (Matrix.GeneralLinearGroup.map (algebraMap (Ol p) (Ql p)) ρ).val.trace =
      (Matrix.GeneralLinearGroup.map (IsLocalRing.residue (Ol p)) ρ).val.trace := by
  have h1 : (Matrix.GeneralLinearGroup.map (algebraMap (Ol p) (Ql p)) ρ).val.trace = ((ρ.val.trace : Ol p) : Ql p) := by
    simp only [Matrix.trace]
    exact (map_sum (algebraMap (Ol p) (Ql p)) _ _).symm
  have h2 : (Matrix.GeneralLinearGroup.map (IsLocalRing.residue (Ol p)) ρ).val.trace =
      IsLocalRing.residue (Ol p) ρ.val.trace := by
    simp only [Matrix.trace]
    exact (map_sum (IsLocalRing.residue (Ol p)) _ _).symm
  rw [h1, h2, residueMap_coe]

end MonodromyTraceIdentity

end DworkFamily.M
end
end
