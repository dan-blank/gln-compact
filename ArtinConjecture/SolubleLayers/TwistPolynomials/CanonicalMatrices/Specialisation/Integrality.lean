import ArtinConjecture.SolubleLayers.TwistPolynomials.Minors
import ForMathlib.Compatibility.MemLp
namespace ArtinSoluble.G.Can.MinorSpecialisation
open Charts
variable {ι Γ R K K' : Type} [Fintype ι] [DecidableEq ι] [Fintype Γ] [DecidableEq Γ] [Group Γ] [CommRing R]

variable {m : Finset (ι × Γ) → R} {s : ι → ι → R} {n : ι}
variable [Field K] [Field K']
set_option synthInstance.maxHeartbeats 200000 in
set_option maxHeartbeats 800000 in
theorem exists_closure [IsDomain R] [IsIntegrallyClosed R] [Algebra R K] [FaithfulSMul R K] [IsAlgClosed K] [IsAlgClosed K']
    [CharZero K] [CharZero K'] (f : R →+* K') : ∃ (C : Type) (_ : CommRing C) (c : R →+* C) (i : C →+* K) (r : C →+* K'),
    Function.Injective i ∧ (∀ a, i (c a) = algebraMap R K a) ∧ (∀ a, r (c a) = f a) ∧ (∀ x : K, IsIntegral R x → x ∈ i.range) ∧
    (∀ x a d, d ≠ 0 → c d * x = c a → x ∈ c.range) ∧ ∀ n ≠ 0, ∃ σ : rootsOfUnity n K' →* Cˣ, ∀ z, r (σ z) = z.1 := by
  obtain ⟨C, _, _, _, _, i, hi, hC⟩ : ∃ (C : Type) (_ : CommRing C) (_ : IsDomain C) (_ : Algebra R C) (_ : Algebra.IsIntegral R C)
      (i : C →ₐ[R] K), Function.Injective i ∧ ∀ x : K, IsIntegral R x → ∃ y, i y = x :=
    ⟨integralClosure R K, inferInstance, inferInstance, inferInstance, inferInstance, Subalgebra.val _, Subtype.val_injective, fun x h => ⟨⟨x, h⟩, rfl⟩⟩
  have := RingHom.ker_isPrime f
  obtain ⟨P, _, hP⟩ := Ideal.exists_ideal_over_prime_of_isIntegral_of_isDomain (S := C) (RingHom.ker f) fun a h => by
    obtain rfl : a = 0 := by simpa using congrArg i (RingHom.mem_ker.1 h)
    simp
  obtain ⟨r, hr⟩ : ∃ r : C →+* K', ∀ a, r (algebraMap R C a) = f a := by
    have : P.LiesOver (RingHom.ker f) := ⟨hP.symm⟩
    let _ := f.kerLift.toAlgebra
    have : FaithfulSMul (R ⧸ RingHom.ker f) K' := (faithfulSMul_iff_algebraMap_injective _ _).2 f.kerLift_injective
    have : Algebra.IsIntegral (R ⧸ RingHom.ker f) (C ⧸ P) := .tower_top R
    have : Module.IsTorsionFree (R ⧸ RingHom.ker f) (C ⧸ P) := Module.isTorsionFree_iff_faithfulSMul.2 inferInstance
    have : Module.IsTorsionFree (R ⧸ RingHom.ker f) K' := Module.isTorsionFree_iff_faithfulSMul.2 inferInstance
    have : Algebra.IsAlgebraic (R ⧸ RingHom.ker f) (C ⧸ P) := Algebra.IsIntegral.isAlgebraic
    let r : C ⧸ P →ₐ[R ⧸ RingHom.ker f] K' := IsAlgClosed.lift
    exact ⟨r.toRingHom.comp (Ideal.Quotient.mk P), fun a => r.commutes (Ideal.Quotient.mk _ a)⟩
  refine ⟨C, _, algebraMap R C, i, r, hi, i.commutes, hr, hC, fun x a d hd e => ?_, fun n hn => ?_⟩
  · let j : FractionRing R →ₐ[R] K := IsFractionRing.liftAlgHom (g := Algebra.ofId R K) (FaithfulSMul.algebraMap_injective R K)
    have k : j (algebraMap R _ a / algebraMap R _ d) = i x := by
      rw [map_div₀, j.commutes, j.commutes, ← i.commutes a, ← e]; simp [hd]
    obtain ⟨y, hy⟩ := IsIntegrallyClosed.isIntegral_iff.1 ((isIntegral_algHom_iff j j.injective).1
      (k ▸ (Algebra.IsIntegral.isIntegral (R := R) x).map i))
    exact ⟨y, hi (by rw [← k, ← hy]; simp)⟩
  · have : NeZero n := ⟨hn⟩
    obtain ⟨z, hz⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot K n
    obtain ⟨z, rfl⟩ := hC z (hz.isIntegral (NeZero.pos n)).tower_top
    replace hz := hz.of_map_of_injective hi
    have hz' : IsPrimitiveRoot (r z) n := Polynomial.isRoot_cyclotomic_iff.1 (by
      simpa using (hz.isRoot_cyclotomic (NeZero.pos n)).map (f := r))
    have s : Function.Surjective (restrictRootsOfUnity r n) := fun y => by
      obtain ⟨k, -, e⟩ := hz'.eq_pow_of_pow_eq_one ((mem_rootsOfUnity' _ _).1 y.2)
      exact ⟨hz.toRootsOfUnity ^ k, by ext; simpa using e⟩
    let E := MulEquiv.ofBijective _ (s.bijective_of_nat_card_le (by rw [hz.card_rootsOfUnity, hz'.card_rootsOfUnity]))
    exact ⟨(Subgroup.subtype _).comp E.symm.toMonoidHom, fun y => congrArg (·.1.1) (E.apply_symm_apply y)⟩
end ArtinSoluble.G.Can.MinorSpecialisation
