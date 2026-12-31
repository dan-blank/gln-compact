import ForMathlib.Compatibility02.Lemmas
later_mathlib

open Polynomial

theorem MulAction.isLocallyConstant_smul {G X : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [MulAction G X] (isOpen : ∀ x : X, IsOpen (stabilizer G x : Set G))
    (x : X) : IsLocallyConstant fun g : G ↦ g • x := by
  let : TopologicalSpace X := ⊥
  have : DiscreteTopology X := ⟨rfl⟩
  have := continuousSMul_iff_stabilizer_isOpen.mpr isOpen
  exact (IsLocallyConstant.iff_continuous _).mpr (by fun_prop)

theorem MulAction.isIntegral_of_finite_orbit {G A B : Type*} [Group G] [CommRing A] [CommRing B]
    [Algebra A B] [MulSemiringAction G B] {b : B} (finite : (orbit G b).Finite) (invariants :
      ∀ a ∈ Subring.closure (orbit G b), (∀ g : G, g • a = a) → a ∈ (algebraMap A B).range) :
    IsIntegral A b := by
  have := finite.fintype
  let q : B[X] := ∏ c : orbit G b, (X - C c.1)
  have fixed (g : G) : g • q = q := by
    rw [Finset.smul_prod']
    exact Fintype.prod_equiv (toPerm g) _ _ fun c ↦ by simp [smul_sub]
  have generated : q ∈ lifts (Subring.closure (orbit G b)).subtype :=
    prod_mem fun c _ ↦ ⟨X - C ⟨c, Subring.subset_closure c.2⟩, by simp⟩
  have lifts : q ∈ lifts (algebraMap A B) := (lifts_iff_coeff_lifts _).2 fun n ↦
    invariants _ (by simpa using (lifts_iff_coeff_lifts _).1 generated n)
      fun g ↦ by rw [← Polynomial.coeff_smul, fixed]
  obtain ⟨p, map_eq, -, monic⟩ := lifts_and_natDegree_eq_and_monic lifts (monic_prod_X_sub_C _ _)
  refine ⟨p, monic, ?_⟩
  rw [← eval_map, map_eq, eval_prod]
  exact Finset.prod_eq_zero (Finset.mem_univ ⟨b, mem_orbit_self b⟩) (by simp)

theorem IsIntegral.finite_orbit {K L : Type*} [Field K] [Field L] [Algebra K L]
    (G : Type*) [Group G]
    [MulSemiringAction G L] [SMulCommClass G K L] {y : L} (hy : IsIntegral K y) :
    (MulAction.orbit G y).Finite :=
  ((minpoly K y).rootSet_finite L).subset <| Set.range_subset_iff.2 fun g ↦
    mem_rootSet.2 ⟨minpoly.ne_zero hy, minpoly.aeval_algHom K (MulSemiringAction.toAlgHom K L g) y⟩

instance instIsIntegralSubtypeMemSubfieldSubfieldAlgEquivSubgroupOfIsAlgebraic {K L : Type*} [Field K] [Field L] [Algebra K L] [Algebra.IsAlgebraic K L]
    (G : Subgroup Gal(L/K)) : Algebra.IsIntegral (FixedPoints.subfield G L) L :=
  inferInstanceAs (Algebra.IsIntegral (IntermediateField.fixedField G) L)

namespace RingHom

variable {G B L : Type*} [Group G] [CommRing B] [MulSemiringAction G B] [CommRing L] [IsDomain L]
  {f f' : B →+* L}

omit [IsDomain L] in
theorem map_eq_of_forall_smul_eq (agree : ∀ a, (∀ g : G, g • a = a) → f' a = f a) {q : B[X]}
    (fixed : ∀ g : G, g • q = q) : q.map f' = q.map f := by
  ext n
  simpa using agree (q.coeff n) fun g ↦ congr(($(fixed g)).coeff n)

theorem exists_apply_eq_apply_smul (agree : ∀ a, (∀ g : G, g • a = a) → f' a = f a) {b : B}
    (finite : (MulAction.orbit G b).Finite) : ∃ g : G, f' b = f (g • b) := by
  have := finite.fintype
  let q : B[X] := ∏ c : MulAction.orbit G b, (X - C c.1)
  have isRoot_iff (χ : B →+* L) (x : L) : (q.map χ).IsRoot x ↔ ∃ g : G, x = χ (g • b) := by
    simp [q, Polynomial.map_prod, eval_prod, Finset.prod_eq_zero_iff, sub_eq_zero,
      MulAction.mem_orbit_iff]
  have fixed (g : G) : g • q = q := by
    rw [Finset.smul_prod']
    exact Fintype.prod_equiv (MulAction.toPerm g) _ _ fun c ↦ by simp [smul_sub]
  rw [← isRoot_iff, ← map_eq_of_forall_smul_eq agree fixed, isRoot_iff]
  exact ⟨1, by rw [one_smul]⟩

theorem exists_eq_comp_smul_of_eqOn_invariants [TopologicalSpace G] [CompactSpace G]
    (locallyConstant : ∀ b : B, IsLocallyConstant fun g : G ↦ g • b)
    (agree : ∀ a, (∀ g : G, g • a = a) → f' a = f a) : ∃ g : G, ∀ b, f' b = f (g • b) := by
  classical
  have closed (b : B) : IsClosed {g : G | f' b = f (g • b)} := ⟨locallyConstant b {c | f' b = f c}ᶜ⟩
  suffices ∀ s : Finset B, ∃ g : G, ∀ b ∈ s, f' b = f (g • b) by
    simpa using CompactSpace.iInter_nonempty closed (by simpa)
  have constant (q : B[X]) : IsLocallyConstant fun g : G ↦ g • q := by
    induction q using Polynomial.induction_on' with
    | add p q hp hq => simpa only [smul_add] using! hp.add hq
    | monomial n b => simpa only [smul_monomial] using! (locallyConstant b).comp (monomial n)
  intro s
  let q : B[X] := ofFn s.card (s.equivFin.symm ·)
  obtain ⟨g, same : q.map f' = (g • q).map f⟩ :=
    exists_apply_eq_apply_smul (f := mapRingHom f) (f' := mapRingHom f')
      (fun _ ↦ map_eq_of_forall_smul_eq agree) (constant q).range_finite
  refine ⟨g, fun b hb ↦ ?_⟩
  simpa [q] using congr(($same).coeff (s.equivFin ⟨b, hb⟩))

end RingHom

theorem AlgEquiv.isLocallyConstant_smul (K : Type*) {Ω : Type*} [Field K] [Field Ω] [Algebra K Ω]
    [Algebra.IsIntegral K Ω] (b : Ω) : IsLocallyConstant fun σ : Gal(Ω/K) ↦ σ • b :=
  MulAction.isLocallyConstant_smul stabilizer_isOpen_of_isIntegral b

instance instIsInvariantAlgEquivOfIsGalois {K Ω : Type*} [Field K] [Field Ω] [Algebra K Ω] [IsGalois K Ω] :
    Algebra.IsInvariant K Ω Gal(Ω/K) :=
  ⟨fun a ↦ (InfiniteGalois.mem_range_algebraMap_iff_fixed a).2⟩
