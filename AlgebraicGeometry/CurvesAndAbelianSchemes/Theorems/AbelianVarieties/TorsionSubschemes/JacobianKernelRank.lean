import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.EndomorphismDegree.JacobianMultiplicationDegree
namespace FermatProofs.S_GoodReductionJacobian_RelativeGroupLaw_isFinite_schemeKerStr_and_finrank_eq_pow_and_finrank_schemeNsmul_eq_pow


open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian

universe u

namespace TorsionKernelRank

variable {K : Type u} [Field K] {A : Scheme.{u}} {f : A ⟶ Spec (CommRingCat.of K)}

local infixl:80 " ⊚ " => NeronModelInfra.schemeHomOverComp

section Points

variable (L : RelativeGroupLaw K f)

theorem compT_mul {T : Scheme.{u}} {t : T ⟶ Spec (CommRingCat.of K)} (z : SchemeHomOver t f)
    (β δ : SchemeHomOver f f) :
    z ⊚ (L.mul f β δ) = L.mul t (z ⊚ β) (z ⊚ δ) := by
  have h := L.mul_natural f t z.1 z.2 β δ
  have e : ∀ δ : SchemeHomOver f f, GoodReductionJacobian.schemeHomOverComp z.1 z.2 δ = z ⊚ δ :=
    fun δ => Subtype.ext rfl
  rw [e, e, e] at h
  exact h

theorem compT_one {T : Scheme.{u}} {t : T ⟶ Spec (CommRingCat.of K)} (z : SchemeHomOver t f) :
    z ⊚ (L.one f) = L.one t := by
  have h := L.one_natural f t z.1 z.2
  have e : GoodReductionJacobian.schemeHomOverComp z.1 z.2 (L.one f) = z ⊚ (L.one f) := Subtype.ext rfl
  rw [e] at h
  exact h

theorem comp_idPoint {T : Scheme.{u}} {t : T ⟶ Spec (CommRingCat.of K)} (x : SchemeHomOver t f) :
    x ⊚ (RelativeGroupLaw.idPoint (f := f)) = x :=
  Subtype.ext (Category.comp_id _)

theorem isHom_nsmul (hc : L.IsCommutative) (n : ℕ) {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of K))
    (x y : SchemeHomOver t f) :
    (L.mul t x y) ⊚ (L.nsmul f n RelativeGroupLaw.idPoint) =
      L.mul t (x ⊚ L.nsmul f n RelativeGroupLaw.idPoint) (y ⊚ L.nsmul f n RelativeGroupLaw.idPoint) := by
  induction n with
  | zero =>
      change (L.mul t x y) ⊚ (L.one f) = L.mul t (x ⊚ L.one f) (y ⊚ L.one f)
      rw [compT_one, compT_one, compT_one, L.one_mul]
  | succ n ih =>
      rw [RelativeGroupLaw.nsmul_succ, compT_mul, compT_mul, compT_mul, ih, comp_idPoint, comp_idPoint,
        comp_idPoint]
      let := L.pointCommGroup hc t
      change (x ⊚ L.nsmul f n RelativeGroupLaw.idPoint * (y ⊚ L.nsmul f n RelativeGroupLaw.idPoint)) * (x * y) =
        (x ⊚ L.nsmul f n RelativeGroupLaw.idPoint * x) * (y ⊚ L.nsmul f n RelativeGroupLaw.idPoint * y)
      exact mul_mul_mul_comm _ _ _ _

end Points

theorem preimage_base_singleton_eq_univ (s : ↥(Spec (CommRingCat.of K))) :
    f.base ⁻¹' {s} = Set.univ := by
  have : Subsingleton ↥(Spec (CommRingCat.of K)) := inferInstanceAs (Subsingleton (PrimeSpectrum K))
  exact Set.eq_univ_of_forall fun _ => Subsingleton.elim _ _

theorem connectedSpace (hA : AbelianSchemePropertyBundle K f) : ConnectedSpace A := by
  have h := hA.connectedFibres (IsLocalRing.closedPoint K)
  have h' : _root_.IsConnected (Set.univ : Set A) := by
    rw [← preimage_base_singleton_eq_univ (f := f) (IsLocalRing.closedPoint K)]
    exact h
  exact connectedSpace_iff_univ.mpr h'

theorem locallyOfFiniteType (hA : AbelianSchemePropertyBundle K f) : LocallyOfFiniteType f := by
  have := hA.smooth
  infer_instance

theorem main [IsAlgClosed K] (L : RelativeGroupLaw K f) (hc : L.IsCommutative)
    (hA : AbelianSchemePropertyBundle K f) (g : ℕ) [SmoothOfRelativeDimension g f]
    (n : ℕ) (hn : n ≠ 0) :
    IsFinite (L.schemeKerStr n) ∧
      (L.schemeKerStr n).finrank (IsLocalRing.closedPoint K) = n ^ (2 * g) ∧
      IsFinite (L.schemeNsmul n) ∧ Flat (L.schemeNsmul n) ∧
      Function.Surjective (L.schemeNsmul n) ∧
      ∀ x : A, (L.schemeNsmul n).finrank x = n ^ (2 * g) := by
  set β : SchemeHomOver f f := L.nsmul f n RelativeGroupLaw.idPoint with hβ

  have hdeg : L.endDegree β = n ^ (2 * g) :=
    GoodReductionJacobian.RelativeGroupLaw.endDegree_nsmul_idPoint_eq_pow K f L hc hA g n
      (Nat.pos_of_ne_zero hn)
  have hdeg_ne : L.endDegree β ≠ 0 := by
    rw [hdeg]; exact pow_ne_zero _ hn

  have hker : IsFinite (L.endKerStr β) := by
    by_contra h
    exact hdeg_ne (RelativeGroupLaw.endDegree_of_not_isFinite L β h)
  have hker' : IsFinite (L.schemeKerStr n) := hker
  have hrank : (L.schemeKerStr n).finrank (IsLocalRing.closedPoint K) = n ^ (2 * g) := by
    have h : L.endDegree β = (L.endKerStr β).finrank (IsLocalRing.closedPoint K) :=
      @RelativeGroupLaw.endDegree_of_isFinite K _ A f L β hker
    rw [hdeg] at h
    exact h.symm

  have : IsProper f := hA.proper
  have : IsFinite β.1 :=
    @GoodReductionJacobian.RelativeGroupLaw.isFinite_of_isFinite_endKerStr K _ A f _ L β
      (fun t x y => isHom_nsmul L hc n t x y) hker
  have : Flat β.1 := GoodReductionJacobian.AbelianSchemePropertyBundle.flat_of_isFinite K hA β
  have : LocallyOfFiniteType f := locallyOfFiniteType hA
  have : ConnectedSpace A := connectedSpace hA
  obtain ⟨hsurj, -, hfin⟩ :=
    GoodReductionJacobian.RelativeGroupLaw.surjective_and_endDegree_eq_finrank_of_isFinite_of_flat K f L β
  have hβ1 : β.1 = L.schemeNsmul n := rfl
  refine ⟨hker', hrank, ?_, ?_, ?_, ?_⟩
  · rw [← hβ1]; infer_instance
  · rw [← hβ1]; infer_instance
  · rw [← hβ1]; exact hsurj
  · intro x
    rw [← hβ1, ← hfin x, hdeg]

end TorsionKernelRank

theorem solution
    (K : Type u) [Field K] [IsAlgClosed K] {A : Scheme.{u}} (f : A ⟶ Spec (CommRingCat.of K))
    (L : RelativeGroupLaw K f) (hc : L.IsCommutative) (hA : AbelianSchemePropertyBundle K f)
    (g : ℕ) [SmoothOfRelativeDimension g f] (n : ℕ) (hn : n ≠ 0) :
    IsFinite (L.schemeKerStr n) ∧
      (L.schemeKerStr n).finrank (IsLocalRing.closedPoint K) = n ^ (2 * g) ∧
      IsFinite (L.schemeNsmul n) ∧ Flat (L.schemeNsmul n) ∧
      Function.Surjective (L.schemeNsmul n) ∧
      ∀ x : A, (L.schemeNsmul n).finrank x = n ^ (2 * g) :=
  TorsionKernelRank.main L hc hA g n hn
end S_GoodReductionJacobian_RelativeGroupLaw_isFinite_schemeKerStr_and_finrank_eq_pow_and_finrank_schemeNsmul_eq_pow
end FermatProofs
section


open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian

universe u

theorem GoodReductionJacobian.RelativeGroupLaw.isFinite_schemeKerStr_and_finrank_eq_pow_and_finrank_schemeNsmul_eq_pow
    (K : Type u) [Field K] [IsAlgClosed K] {A : Scheme.{u}} (f : A ⟶ Spec (CommRingCat.of K))
    (L : RelativeGroupLaw K f) (hc : L.IsCommutative) (hA : AbelianSchemePropertyBundle K f)
    (g : ℕ) [SmoothOfRelativeDimension g f] (n : ℕ) (hn : n ≠ 0) :
    IsFinite (L.schemeKerStr n) ∧
      (L.schemeKerStr n).finrank (IsLocalRing.closedPoint K) = n ^ (2 * g) ∧
      IsFinite (L.schemeNsmul n) ∧ Flat (L.schemeNsmul n) ∧
      Function.Surjective (L.schemeNsmul n) ∧
      ∀ x : A, (L.schemeNsmul n).finrank x = n ^ (2 * g) := by p2m_exact_reverting @_root_.FermatProofs.S_GoodReductionJacobian_RelativeGroupLaw_isFinite_schemeKerStr_and_finrank_eq_pow_and_finrank_schemeNsmul_eq_pow.solution
end
