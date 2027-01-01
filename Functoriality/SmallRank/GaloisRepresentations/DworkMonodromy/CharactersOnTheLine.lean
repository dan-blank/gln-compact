import Functoriality.SmallRank.GaloisRepresentations.DworkMonodromy.Statement
import Functoriality.SmallRank.GaloisRepresentations.DworkMonodromy.GroupTheoryStatements
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing Polynomial IntermediateField

noncomputable section
namespace DworkFamily.M.MonodromyTraceIdentity

theorem fix_root {N : ℕ} {σ : G} (hσ : σ ∈ Gal (cyc N)) {z : Qb} (hz : z ^ N = 1) : σ z = z :=
  (IntermediateField.mem_fixingSubgroup_iff _ _).1 hσ z (subset_adjoin _ _ hz)

def IsOverCyclotomicGalois (N : ℕ) (g : GK) : Prop := ∃ σ ∈ Gal (cyc N), Over g σ ∧ ∃ z : Qb, z ^ N = 1 ∧ g tt = kc z * tt

theorem Gm_one (N : ℕ) : IsOverCyclotomicGalois N 1 := ⟨1, one_mem _, fun _ => rfl, 1, one_pow _, by simp [constant_one₃]⟩

theorem Gm_mul {N : ℕ} {g h : GK} (hg : IsOverCyclotomicGalois N g) (hh : IsOverCyclotomicGalois N h) : IsOverCyclotomicGalois N (g * h) := by
  obtain ⟨σ, hσ, ho, z, hz, ht⟩ := hg
  obtain ⟨σ', hσ', ho', z', hz', ht'⟩ := hh
  refine ⟨σ * σ', mul_mem hσ hσ', fun x => ?_, z * z', by rw [mul_pow, hz, hz', one_mul], ?_⟩
  · show g (h (kc x)) = _
    rw [ho', ho]; rfl
  · show g (h tt) = _
    rw [ht', map_mul, ho, ht, fix_root hσ hz', constant_mul₃]; ring

theorem Gm_inv {N : ℕ} {g : GK} (hg : IsOverCyclotomicGalois N g) : IsOverCyclotomicGalois N g⁻¹ := by
  obtain ⟨σ, hσ, ho, z, hz, ht⟩ := hg
  have hov : Over g⁻¹ σ⁻¹ := fun x => by
    show g.symm _ = _
    rw [RingEquiv.symm_apply_eq, ho]
    show _ = kc (σ (σ⁻¹ x))
    simp
  refine ⟨σ⁻¹, inv_mem hσ, hov, z⁻¹, by rw [inv_pow, hz, inv_one], ?_⟩
  have hz0 : z ≠ 0 := fun h => by
    rw [h, show kc 0 = 0 by simp [constant_eq_algebraMap₂], zero_mul, map_eq_zero_iff _ g.injective] at ht
    exact transc (ht ▸ isAlgebraic_zero)
  show g.symm tt = _
  rw [RingEquiv.symm_apply_eq, map_mul, ho, ht, ← mul_assoc, ← constant_mul₃, map_inv₀, fix_root hσ hz,
    inv_mul_cancel₀ hz0, constant_one₃, one_mul]

theorem Geo_gm {N : ℕ} {h : GK} (hh : Geo h) : IsOverCyclotomicGalois N h :=
  ⟨1, one_mem _, hh.1, 1, one_pow _, by rw [hh.2, constant_one₃, one_mul]⟩

theorem Geo_mul {g h : GK} (hg : Geo g) (hh : Geo h) : Geo (g * h) :=
  ⟨fun x => by show g (h _) = _; rw [hh.1, hg.1]; rfl, by show g (h tt) = _; rw [hh.2, hg.2]⟩

theorem Geo_inv {g : GK} (hg : Geo g) : Geo g⁻¹ :=
  ⟨fun x => by show g.symm _ = _; rw [RingEquiv.symm_apply_eq, hg.1]; rfl,
    by show g.symm _ = _; rw [RingEquiv.symm_apply_eq, hg.2]⟩

theorem Geo_one : Geo 1 := ⟨fun _ => rfl, rfl⟩

theorem Geo_pow {g : GK} (hg : Geo g) (k : ℕ) : Geo (g ^ k) := by
  induction k with
  | zero => exact Geo_one
  | succ k ih => rw [pow_succ]; exact Geo_mul ih hg

structure IsOpenMultiplicativeFunction {A : Type} [CommGroup A] (N : ℕ) (L : GK → A) : Prop where
  mul : ∀ g h, IsOverCyclotomicGalois N g → IsOverCyclotomicGalois N h → L (g * h) = L g * L h
  opn : ∃ S : Finset Kb, ∀ g, IsOverCyclotomicGalois N g → (∀ y ∈ S, g y = y) → L g = 1

section HL
variable {A : Type} [CommGroup A] {N : ℕ} {L : GK → A} (hL : IsOpenMultiplicativeFunction N L)
include hL
theorem IsOpenMultiplicativeFunction.one : L 1 = 1 := by
  have := hL.mul 1 1 (Gm_one N) (Gm_one N)
  rw [mul_one] at this
  exact (mul_eq_left.1 this.symm)
theorem IsOpenMultiplicativeFunction.inv {g : GK} (hg : IsOverCyclotomicGalois N g) : L g⁻¹ = (L g)⁻¹ := by
  have := hL.mul g g⁻¹ hg (Gm_inv hg)
  rw [mul_inv_cancel, hL.one] at this
  exact eq_inv_of_mul_eq_one_right this.symm
theorem IsOpenMultiplicativeFunction.conj {g h : GK} (hg : IsOverCyclotomicGalois N g) (hh : IsOverCyclotomicGalois N h) : L (g * h * g⁻¹) = L h := by
  rw [hL.mul _ _ (Gm_mul hg hh) (Gm_inv hg), hL.mul _ _ hg hh, hL.inv hg]
  exact mul_inv_cancel_comm _ _
theorem IsOpenMultiplicativeFunction.pow {g : GK} (hg : IsOverCyclotomicGalois N g) (k : ℕ) : L (g ^ k) = L g ^ k := by
  induction k with
  | zero => simpa using hL.one
  | succ k ih =>
    have hk : IsOverCyclotomicGalois N (g ^ k) := by
      clear ih; induction k with
      | zero => exact Gm_one N
      | succ k ih => rw [pow_succ]; exact Gm_mul ih hg
    rw [pow_succ, hL.mul _ _ hk hg, ih, pow_succ]
end HL

abbrev rA (a : Kb ≃ₐ[Qb] Kb) : GK := a.toRingEquiv

theorem exists_kummer_roots_character_eq_one {A : Type} [CommGroup A] {N : ℕ} {L : GK → A} (kum : KummerCoversOfLine) (hL : IsOpenMultiplicativeFunction N L) (Z : Finset Qb)
    (hun : ∀ (a : Qb) (p : MoretBaillyTheory.PlaceOverPoint₂ a), a ∉ Z → ∀ h, Geo h → (∀ z, h z ∈ p.O ↔ z ∈ p.O) → L h = 1) :
    ∃ (M : ℕ) (y : Qb → Kb), 0 < M ∧ (∀ a ∈ Z, y a ^ M = tt - algebraMap Qb Kb a) ∧
      ∀ h, Geo h → (∀ a ∈ Z, h (y a) = y a) → L h = 1 := by
  obtain ⟨S, hS⟩ := hL.opn
  have hG : ∀ g : Kb ≃ₐ[Qb] Kb, g tt = tt → Geo (rA g) := fun g hg => ⟨over_alg g, hg⟩
  let H : Subgroup (Kb ≃ₐ[Qb] Kb) :=
    { carrier := {g | g tt = tt ∧ L (rA g) = 1}
      one_mem' := ⟨rfl, hL.one⟩
      mul_mem' := fun {a b} ha hb => ⟨by
          show a (b tt) = tt
          rw [hb.1, ha.1], by
          have : rA (a * b) = rA a * rA b := rfl
          rw [this, hL.mul _ _ (Geo_gm (hG a ha.1)) (Geo_gm (hG b hb.1)), ha.2, hb.2, one_mul]⟩
      inv_mem' := fun {a} ha => ⟨by
          show a.symm tt = tt
          rw [AlgEquiv.symm_apply_eq, ha.1], by
          have : rA a⁻¹ = (rA a)⁻¹ := rfl
          rw [this, hL.inv (Geo_gm (hG a ha.1)), ha.2, inv_one]⟩ }
  have hpi : ∀ g : Kb ≃ₐ[Qb] Kb, g ∈ GaloisGroupFixing Qb Kb tt → g tt = tt := fun g hg => hg
  obtain ⟨M, y, hM, hy, hfix⟩ := kum Qb Kb tt H S Z transc alg_tt (fun g hg => hg.1) (fun g hg h hh => by
      have h1 := hG g (hpi g hg)
      have h2 := hG h (hpi h hh)
      have hc : rA (g * h * g⁻¹ * h⁻¹) = rA g * rA h * (rA g)⁻¹ * (rA h)⁻¹ := rfl
      refine ⟨?_, ?_⟩
      · exact (Geo_mul (Geo_mul (Geo_mul h1 h2) (Geo_inv h1)) (Geo_inv h2)).2
      · rw [hc, hL.mul _ _ (Gm_mul (Gm_mul (Geo_gm h1) (Geo_gm h2)) (Gm_inv (Geo_gm h1)))
          (Gm_inv (Geo_gm h2)), hL.conj (Geo_gm h1) (Geo_gm h2), hL.inv (Geo_gm h2), mul_inv_cancel])
    (fun g hg hfix => ⟨hpi g hg, hS _ (Geo_gm (hG g (hpi g hg))) hfix⟩)
    (fun a O ha hO g hg => by
      obtain ⟨p, rfl⟩ := exists_place_of_isPlaceOver₃ hO
      exact ⟨hpi g hg.1, hun a p ha _ (hG g (hpi g hg.1)) hg.2.1⟩)
  refine ⟨M, y, hM, hy, fun h hh hf => ?_⟩
  exact (hfix (toAlg h hh.1) hh.2 hf).2

theorem ratio_const {h : GK} {y f : Kb} {m : ℕ} (hm : 0 < m) (hy0 : y ≠ 0) (hy : y ^ m = f) (hf : h f = f) :
    ∃ c : Qb, c ^ m = 1 ∧ h y = kc c * y := by
  have hx : (h y / y) ^ m = 1 := by
    rw [div_pow, ← map_pow, hy, hf, ← hy]
    exact div_self (pow_ne_zero _ hy0)
  obtain ⟨c, hc⟩ := KummerLagrangeResolvent.root_in_k (k := Qb) hm hx
  refine ⟨c, constant_inj₂ ?_, ?_⟩
  · rw [constant_pow₂, constant_one₃]; exact (congrArg (· ^ m) hc).trans hx
  · show h y = algebraMap Qb Kb c * y
    rw [hc]; field_simp

theorem cyc_eq {N : ℕ} {ζ : Qb} (hζ : IsPrimitiveRoot ζ N) (hN : 0 < N) : cyc N = ℚ⟮ζ⟯ := by
  haveI : NeZero N := ⟨hN.ne'⟩
  apply le_antisymm
  · refine adjoin_le_iff.2 fun z hz => ?_
    obtain ⟨i, -, rfl⟩ := hζ.eq_pow_of_pow_eq_one hz
    exact pow_mem (mem_adjoin_simple_self ℚ ζ) i
  · exact adjoin_simple_le_iff.2 (subset_adjoin _ _ hζ.pow_eq_one)

theorem root_in_cyc {N : ℕ} (hN : Odd N) {ρ : Qb} {m : ℕ} (hm : 0 < m) (hρ : ρ ^ m = 1) (hc : ρ ∈ cyc N) :
    ρ ^ (2 * N) = 1 := by
  have hN0 : 0 < N := hN.pos
  haveI : NeZero N := ⟨hN0.ne'⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot Qb N
  rw [cyc_eq hζ hN0] at hc
  haveI : IsCyclotomicExtension {N} ℚ ℚ⟮ζ⟯ := hζ.intermediateField_adjoin_isCyclotomicExtension ℚ
  haveI : NumberField ℚ⟮ζ⟯ := IsCyclotomicExtension.numberField {N} ℚ _
  have hz' : IsPrimitiveRoot (AdjoinSimple.gen ℚ ζ) N := by
    exact IsPrimitiveRoot.of_map_of_injective (f := (algebraMap ℚ⟮ζ⟯ Qb)) hζ (algebraMap ℚ⟮ζ⟯ Qb).injective
  have hfin : IsOfFinOrder (⟨ρ, hc⟩ : ℚ⟮ζ⟯) :=
    isOfFinOrder_iff_pow_eq_one.2 ⟨m, hm, Subtype.ext (by simpa using hρ)⟩
  obtain ⟨r, -, hr⟩ := hz'.exists_pow_or_neg_mul_pow_of_isOfFinOrder hN hfin
  have hz1 : ζ ^ N = 1 := hζ.pow_eq_one
  have hρ' : ρ = ζ ^ r ∨ ρ = -ζ ^ r := by
    rcases hr with h | h
    · exact Or.inl (by simpa using congrArg (algebraMap ℚ⟮ζ⟯ Qb) h)
    · exact Or.inr (by simpa using congrArg (algebraMap ℚ⟮ζ⟯ Qb) h)
  rcases hρ' with h | h
  · rw [h, ← pow_mul, mul_comm r, mul_assoc, mul_comm 2, mul_assoc, pow_mul, hz1, one_pow]
  · rw [h, neg_pow, Even.neg_one_pow (by simp), one_mul, ← pow_mul, mul_comm r, mul_assoc, mul_comm 2,
      mul_assoc, pow_mul, hz1, one_pow]

theorem mem_cyc_of_fix {N : ℕ} {ρ : Qb} (h : ∀ σ ∈ Gal (cyc N), σ ρ = ρ) : ρ ∈ cyc N := by
  rw [← InfiniteGalois.fixedField_fixingSubgroup (cyc N)]
  exact fun σ => h σ σ.2

end DworkFamily.M.MonodromyTraceIdentity
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing Polynomial IntermediateField

noncomputable section
namespace DworkFamily.M.MonodromyTraceIdentity

section rs
variable {p : ℕ} [Fact p.Prime]

theorem mem_integers_of_pow_eq_one₂ {z : Ql p} {m : ℕ} (hm : 0 < m) (h : z ^ m = 1) : z ∈ Ol p :=
  ((Ol p).valuation_le_one_iff _).1 (val_root (Ol p) hm h (map_one _)).le

variable (j : Qb →+* Ql p)

abbrev io (x : Qb) : kl p := rs p (j x)

end rs

end DworkFamily.M.MonodromyTraceIdentity
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing Polynomial IntermediateField

noncomputable section
namespace DworkFamily.M.MonodromyTraceIdentity

theorem K0_le (N n u : ℕ) : K0 N n u ≤ cyc N := by
  refine adjoin_le_iff.2 ?_
  rintro y ⟨z, hz, rfl⟩
  refine sum_mem fun i _ => pow_mem ?_ _
  exact subset_adjoin _ _ hz

theorem fd_cyc {N : ℕ} (hN : 0 < N) : FiniteDimensional ℚ (cyc N) := by
  haveI : NeZero N := ⟨hN.ne'⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot Qb N
  rw [cyc_eq hζ hN]
  exact IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral ζ)

theorem fd_K0 {N : ℕ} (hN : 0 < N) (n u : ℕ) : FiniteDimensional ℚ (K0 N n u) := by
  haveI := fd_cyc hN
  exact Module.Finite.of_injective (IntermediateField.inclusion (K0_le N n u)).toLinearMap
    (IntermediateField.inclusion (K0_le N n u)).injective

section
variable {N n u p : ℕ} [Fact p.Prime] {j : Qb →+* Ql p} {J : Jac p j} (F : Fam N n u p j J)

theorem reductionGL_one : rd (1 : GL (Fin n) (Ol p)) = 1 := map_one _

structure Ctx (p0 : MoretBaillyTheory.PlaceOverPoint₂ (0 : Qb)) (X0 : GL (Fin n) (kl p)) : Prop where
  par : Par N n u
  hp : ¬ p ∣ 2 * N
  at0 : IsAdaptedBasisAtZero F p0 X0
  geo : ∀ g, Geo g → IsDiagonalGL (X0⁻¹ * F.rhob g * X0)

variable {F} {p0 : MoretBaillyTheory.PlaceOverPoint₂ (0 : Qb)} {X0 : GL (Fin n) (kl p)} (c : Ctx F p0 X0)
include c

theorem Ctx.N0 : 0 < N := by have := c.par.three; omega

omit c in
theorem geo_of {g' g : GK} {σ : G} {z : Qb} (h1 : Over g' σ) (h2 : Over g σ) (h3 : g' tt = kc z * tt)
    (h4 : g tt = kc z * tt) : Geo (g'⁻¹ * g) := by
  refine ⟨fun x => ?_, ?_⟩
  · show g'.symm (g (kc x)) = kc x
    rw [h2, RingEquiv.symm_apply_eq, h1]
  · show g'.symm (g tt) = tt
    rw [h4, RingEquiv.symm_apply_eq, h3]

end
end DworkFamily.M.MonodromyTraceIdentity
end
end
