import Motives.AbelianVarieties.ClassicalResults.Families.VersalFamily.Statements
import Motives.AbelianVarieties.ClassicalResults.AbelianVarieties.Rosati.TraceForm
import Results.Clauses.AbelianVarieties.Endomorphisms.EndomorphismRing

set_option autoImplicit false

noncomputable section
namespace AbelianMotives.ClassicalResults₂.FaltingsTheorems
open CategoryTheory AlgebraicGeometry MonObj

namespace Ring
section
variable {k V : Type} [Field k] [CharZero k] [AddCommGroup V] [Module k V] {E : Submonoid (Module.End k V)}

theorem exists_multiple (hz : ∀ (c : ℤ), ∀ f ∈ E, ∀ g ∈ E, c • f + g ∈ E) {n : ℕ} (s : Finset (Fin n)) (q : Fin n → ℚ)
    (f : Fin n → E) : ∃ m : ℤ, m ≠ 0 ∧ m • ∑ j ∈ s, (q j : k) • (f j).1 ∈ E := by
  have h0 : (0 : Module.End k V) ∈ E := by simpa using hz (-1) 1 E.one_mem 1 E.one_mem
  induction s using Finset.induction_on with
  | empty => exact ⟨1, one_ne_zero, by simpa using h0⟩
  | insert a s ha ih =>
    obtain ⟨m, hm, h⟩ := ih
    refine ⟨(q a).den * m, mul_ne_zero (by exact_mod_cast (q a).den_ne_zero) hm, ?_⟩
    have := hz (m * (q a).num) _ (f a).2 _ (hz (q a).den _ h _ h0)
    have hd : ((q a).den : k) ≠ 0 := Nat.cast_ne_zero.2 (q a).den_ne_zero
    have e : (((q a).den * m : ℤ) : k) * (q a : k) = ((m * (q a).num : ℤ) : k) := by
      rw [Rat.cast_def]
      push_cast
      field_simp
    rw [Finset.sum_insert ha, smul_add, ← Int.cast_smul_eq_zsmul k _ (_ • (f a).1), smul_smul, e, Int.cast_smul_eq_zsmul, mul_smul _ m]
    rwa [add_zero] at this

theorem eq_zero (hz : ∀ (c : ℤ), ∀ f ∈ E, ∀ g ∈ E, c • f + g ∈ E) (hq : ∀ f ∈ E, ∃ t : ℚ, LinearMap.trace k V f = t)
    (hn : ∀ f ∈ E, f ≠ 0 → ∃ g ∈ E, LinearMap.trace k V (f * g) ≠ 0) {x : Module.End k V}
    (hx : x ∈ Submodule.span k (E : Set (Module.End k V))) (h : ∀ g ∈ E, LinearMap.trace k V (x * g) = 0) : x = 0 := by
  classical
  obtain ⟨n, c, f, rfl⟩ := Submodule.mem_span_set'.1 hx
  have key (l : k →ₗ[ℚ] ℚ) : ∑ j, (l (c j) : k) • (f j).1 = 0 := by
    obtain ⟨m, hm, hy⟩ := exists_multiple hz Finset.univ (fun j => l (c j)) f
    have hm' : (m : k) ≠ 0 := Int.cast_ne_zero.2 hm
    rw [← Int.cast_smul_eq_zsmul k] at hy
    by_contra ne
    obtain ⟨g, hg, t0⟩ := hn _ hy (smul_ne_zero hm' ne)
    choose t ht using fun j => hq _ (E.mul_mem (f j).2 hg)
    have a := congrArg l (h g hg)
    simp only [Finset.sum_mul, smul_mul_assoc, map_sum, map_smul, ht, smul_eq_mul, map_zero] at a t0
    have b : ∑ j, l (c j) * t j = 0 := by
      rw [← a]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [mul_comm (c j), ← Rat.smul_def, map_smul, smul_eq_mul, mul_comm]
    refine t0 (mul_eq_zero_of_right _ ?_)
    exact_mod_cast b
  let b := Module.Basis.ofVectorSpace ℚ k
  let s := Finset.univ.biUnion fun j => (b.repr (c j)).support
  have hc (j) : c j = ∑ i ∈ s, b i * (b.coord i (c j) : k) := by
    conv_lhs => rw [← b.linearCombination_repr (c j), Finsupp.linearCombination_apply]
    rw [Finsupp.sum_of_support_subset _ (s := s) (Finset.subset_biUnion_of_mem (fun j => (b.repr (c j)).support) (Finset.mem_univ j))
      (fun i (a : ℚ) => a • b i) fun i _ => zero_smul _ _]
    exact Finset.sum_congr rfl fun i _ => by rw [Rat.smul_def, mul_comm, Module.Basis.coord_apply]
  calc ∑ j, c j • (f j).1 = ∑ j, ∑ i ∈ s, b i • (b.coord i (c j) : k) • (f j).1 :=
        Finset.sum_congr rfl fun j _ => by
          conv_lhs => rw [hc j, Finset.sum_smul]
          exact Finset.sum_congr rfl fun i _ => mul_smul _ _ _
    _ = 0 := by
        rw [Finset.sum_comm]
        exact Finset.sum_eq_zero fun i _ => by rw [← Finset.smul_sum, key, smul_zero]

omit [CharZero k] in
theorem semisimple [FiniteDimensional k V] (R : Subalgebra k (Module.End k V))
    (h : ∀ x ∈ R, (∀ g ∈ R, LinearMap.trace k V (x * g) = 0) → x = 0) : IsSemisimpleRing R := by
  have : IsArtinianRing R := IsArtinianRing.of_finite k R
  refine IsArtinianRing.isSemisimpleRing_iff_jacobson.2 (eq_bot_iff.2 fun x hx => Subtype.ext (h _ x.2 fun g hg => ?_))
  obtain ⟨n, hn⟩ := IsSemiprimaryRing.isNilpotent (R := R)
  have m : (⟨g, hg⟩ * x) ^ n ∈ Ring.jacobson R ^ n := Ideal.pow_mem_pow (Ideal.mul_mem_left _ _ hx) n
  rw [hn] at m
  have z : IsNilpotent (g * x.1) := ⟨n, congrArg Subtype.val (show ((⟨g, hg⟩ : R) * x) ^ n = 0 from m)⟩
  rw [LinearMap.trace_mul_comm]
  exact (LinearMap.isNilpotent_trace_of_isNilpotent z).eq_zero
end

open MainClauses.AbelianCuspForms Rosati.TraceForm
variable {K : Type} [Field K] [NumberField K] {ℓ : ℕ} [Fact ℓ.Prime] {V W : Type} [AddCommGroup V] [Module ℚ_[ℓ] V]
  [AddCommGroup W] [Module ℚ_[ℓ] W] {ρ : Representation ℚ_[ℓ] (GaloisGroup K) V} {τ : Representation ℚ_[ℓ] (GaloisGroup K) W}
  {A : AbelianVariety K}

end Ring

end AbelianMotives.ClassicalResults₂.FaltingsTheorems
