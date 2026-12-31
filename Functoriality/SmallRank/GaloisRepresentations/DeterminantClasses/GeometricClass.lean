import Functoriality.SmallRank.GaloisRepresentations.DeterminantClasses.CurveStepStatement
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Valuations.ValuationExtensions.ResidueFieldAlgebraicallyClosed
import Functoriality.SmallRank.GaloisRepresentations.DworkMonodromy.GroupTheoryStatements
import Functoriality.SmallRank.GaloisRepresentations.DworkMonodromy.CharactersOnTheLine
import Functoriality.SmallRank.GaloisRepresentations.DworkMonodromy.KummerCovers

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing Polynomial IntermediateField
open DworkFamily DworkFamily.M DworkFamily.M.MonodromyTraceIdentity

noncomputable section
namespace DworkFamily.Q.GeometricDetClass

theorem root_exists {n N M : ℕ} (hn : n.Prime) (hn2 : n ≠ 2) (hN : Odd N) (hnN : ¬ n ∣ N) (hM : 0 < M) :
    ∃ (s : G) (b : ℕ), s ∈ Gal (cyc N) ∧ (∀ ξ : Qb, ξ ^ M = 1 → s ξ = ξ ^ b) ∧ ¬ b ≡ 1 [MOD n] := by
  have hnM : 0 < n * M := Nat.mul_pos hn.pos hM
  have : NeZero (n * M) := ⟨hnM.ne'⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot Qb (n * M)
  have hρ : IsPrimitiveRoot (ζ ^ M) n := hζ.pow hnM (mul_comm _ _)
  have hnot : ζ ^ M ∉ cyc N := fun hc => by
    have h1 := root_in_cyc hN hn.pos hρ.pow_eq_one hc
    have h2 := hρ.dvd_of_pow_eq_one _ h1
    rcases (Nat.Prime.dvd_mul hn).1 h2 with h | h
    · exact hn2 ((Nat.prime_dvd_prime_iff_eq hn Nat.prime_two).1 h)
    · exact hnN h
  obtain ⟨s, hs, hne⟩ : ∃ s ∈ Gal (cyc N), s (ζ ^ M) ≠ ζ ^ M := by
    by_contra hc
    push Not at hc
    exact hnot (mem_cyc_of_fix hc)
  have h1 : (s ζ) ^ (n * M) = 1 := by
    rw [← map_pow, hζ.pow_eq_one, map_one]
  obtain ⟨b, -, hb⟩ := hζ.eq_pow_of_pow_eq_one h1
  refine ⟨s, b, hs, fun ξ hξ => ?_, fun hb1 => hne ?_⟩
  · have h2 : ξ ^ (n * M) = 1 := by rw [mul_comm, pow_mul, hξ, one_pow]
    obtain ⟨i, -, rfl⟩ := hζ.eq_pow_of_pow_eq_one h2
    rw [map_pow, ← hb, ← pow_mul, ← pow_mul, mul_comm]
  · rw [map_pow, ← hb, ← pow_mul, mul_comm, pow_mul, pow_eq_pow_mod b hρ.pow_eq_one, hb1,
      ← pow_eq_pow_mod 1 hρ.pow_eq_one, pow_one]

theorem over_inv {h : GK} {s : G} (ho : Over h s) : Over h⁻¹ s⁻¹ := fun x => by
  show h.symm _ = _
  rw [RingEquiv.symm_apply_eq, ho]
  show _ = kc (s (s⁻¹ x))
  simp

theorem geo_conj {g h : GK} {s : G} (hg : Geo g) (ho : Over h s) (ht : h tt = tt) : Geo (h * g * h⁻¹) := by
  have hi := over_inv ho
  refine ⟨fun x => ?_, ?_⟩
  · show h (g (h⁻¹ (kc x))) = _
    rw [hi, hg.1, ho]
    show kc (s (s⁻¹ x)) = _
    simp
  · show h (g (h.symm tt)) = tt
    have : h.symm tt = tt := by rw [RingEquiv.symm_apply_eq, ht]
    rw [this, hg.2, ht]

theorem geo_pow_apply {g : GK} (hg : Geo g) {y : Kb} {c : Qb} (h : g y = kc c * y) (b : ℕ) :
    (g ^ b) y = kc (c ^ b) * y := by
  induction b with
  | zero => simp [constant_one₃]
  | succ b ih =>
    rw [pow_succ']
    show g ((g ^ b) y) = _
    rw [ih, map_mul, hg.1, h, pow_succ, constant_mul₃]
    show kc (c ^ b) * (kc c * y) = _
    ring

theorem conj_apply {g h : GK} {s : G} {y f : Kb} {M b : ℕ} (hM : 0 < M) (hg : Geo g) (ho : Over h s)
    (hb : ∀ ξ : Qb, ξ ^ M = 1 → s ξ = ξ ^ b) (hy : y ^ M = f) (hf : h f = f) (hgf : g f = f) (hy0 : y ≠ 0) :
    (h * g * h⁻¹) y = (g ^ b) y := by
  have hy' : (h.symm y) ^ M = f := by
    rw [← map_pow, hy, RingEquiv.symm_apply_eq, hf]
  have hy0' : h.symm y ≠ 0 := fun h0 => hy0 (by simpa using h0)
  obtain ⟨c, hc, hgc⟩ := ratio_const hM hy0' hy' hgf
  have hx : (y / h.symm y) ^ M = 1 := by
    rw [div_pow, hy, hy', div_self]
    rw [← hy]
    exact pow_ne_zero _ hy0
  obtain ⟨e, he⟩ := KummerLagrangeResolvent.root_in_k (k := Qb) hM hx
  have hye : y = kc e * h.symm y := by
    show y = algebraMap Qb Kb e * _
    rw [he]
    field_simp
  have hgy : g y = kc c * y := by
    conv_lhs => rw [hye]
    rw [map_mul, hg.1, hgc]
    conv_rhs => rw [hye]
    show kc e * _ = _
    ring
  rw [geo_pow_apply hg hgy b]
  show h (g (h.symm y)) = _
  rw [hgc, map_mul, ho, hb c hc, RingEquiv.apply_symm_apply]

section
variable {N n u p : ℕ} [Fact p.Prime] {jp : Qb →+* Ql p} {Jp : Jac p jp} (Fp : Fam N n u p jp Jp)

omit [Fact p.Prime] in
theorem conj_mul_eq_conj_mul_conj {K : Type} [Field K] (X A B : GL (Fin n) K) : X * (A * B) * X⁻¹ = (X * A * X⁻¹) * (X * B * X⁻¹) := by
  group

end
end DworkFamily.Q.GeometricDetClass
