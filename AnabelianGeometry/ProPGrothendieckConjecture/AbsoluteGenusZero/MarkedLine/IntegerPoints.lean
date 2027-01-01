import AnabelianGeometry.ProPGrothendieckConjecture.CuspidalExtensions.Curves.SystemsOfRoots
import AnabelianGeometry.ProPGrothendieckConjecture.CuspidalExtensions.Curves.ConstantExtension
import AnabelianGeometry.ProPGrothendieckConjecture.CurveGroupHomomorphisms.ConstantsQuadraticExtension
import AnabelianGeometry.ProPGrothendieckConjecture.CurvesBelowTowers.GeometricGroupComparison

noncomputable section
namespace ProPGrothendieck.AbsoluteGenusZero
open Multiplicative ProPGrothendieck.CuspidalExtension ProPGrothendieck.MeasureValuedCocycles AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch
open AbsoluteGrothendieck.CurveSurfaceGroup (Grp IsCuspGeneratorFamily NuO Ine Eps FixesMaxProPUnramifiedExtension)
open scoped IntermediateField
section
variable {p : ℕ} [Fact p.Prime] {C : FunctionFieldGaloisData} {P : Type} [Group P] [TopologicalSpace P] [Pf P]
theorem image_inertia_eq_range_oneParameter (hP : IsProPGroup₃ p P) {π : C.H →* P} (hπ : Continuous π) {ε : ℕ → C.k} {V O} {ν : C.H} (hε : Eps p ε) (hν : NuO p ε V O ν)
    (e : Multiplicative ℤ_[p] →* P) (ec : Continuous e) (he : e (ofAdd 1) = π ν) : π '' {δ | Ine V O δ} = Set.range e := by
  have := puncturedCurve_functionField_charZero C
  have hp : p.Prime := Fact.out
  have : IsAlgClosed C.Ω := IsAlgClosure.isAlgClosed (R := C.M)
  have : Algebra.IsAlgebraic C.M C.Ω := IsAlgClosure.isAlgebraic
  have en : ∀ m : ℕ, e (ofAdd (m : ℤ_[p])) = π (ν ^ m) := fun m => by
    rw [map_pow, ← he, ← map_pow, ← ofAdd_nsmul, nsmul_one]
  refine Set.Subset.antisymm ?_ ?_
  · rintro _ ⟨δ, hI, rfl⟩
    by_contra n
    obtain ⟨N, hN⟩ := exists_openNormalSubgroup_coset_subset_nhds ((isCompact_range ec).isClosed.isOpen_compl.mem_nhds n)
    obtain ⟨k, hk⟩ := hP N.toOpenSubgroup
    have hn : 0 < p ^ k := pow_pos hp.pos k
    have : NeZero (p ^ k) := ⟨hn.ne'⟩
    have := finite_quotient_openNormalSubgroup N
    obtain ⟨t, ht⟩ := AbsoluteGrothendieck.ClassGroupPTorsion.C.cutex_exists_isUnif V
    obtain ⟨r, hr⟩ := IsAlgClosed.exists_pow_nat_eq (algebraMap C.M C.Ω t) hn
    have t0 : algebraMap C.M C.Ω t ≠ 0 := (map_ne_zero _).2 ht.1
    have r0 : r ≠ 0 := fun h => t0 (by rw [← hr, h, zero_pow hn.ne'])
    obtain ⟨m, -, hm⟩ := (((hε k).1.map_of_injective (algebraMap C.k C.M).injective).map_of_injective (algebraMap C.M C.Ω).injective).eq_pow_of_pow_eq_one
      (ξ := δ r / r) (by rw [div_pow, ← map_pow, hr, δ.commutes, div_self t0])
    have h1 := (AbsoluteGrothendieck.CurveSurfaceGroup.inertia_image_finite_pGroup_holds p C.k C.M C.Ω ε V hε).2.2 O ν δ t k m r (P ⧸ N.toSubgroup) ((QuotientGroup.mk' N.toSubgroup).comp π) hν hI ht (dvd_of_eq hk)
      ((isLocallyConstant_quotient_mk_openNormalSubgroup N).comp_continuous hπ) hr ((eq_div_iff r0).1 hm).symm
    exact hN (π (ν ^ m)) (h1.trans (map_pow _ _ _).symm) ⟨_, en m⟩
  · have cl : IsClosed {δ : C.H | Ine V O δ} := by
      refine isOpen_compl_iff.1 (isOpen_iff_mem_nhds.2 fun δ hδ => ?_)
      obtain ⟨z, hz⟩ := not_forall.1 fun h => hδ ⟨hν.1.1, h⟩
      exact Filter.mem_of_superset ((AbsoluteGrothendieck.CurveSurfaceGroup.isOpen_setOf_algEquiv_apply_eq z (δ z)).mem_nhds rfl) fun γ (h : γ z = δ z) k => hz (h ▸ k.2 z)
    have c2 := (cl.isCompact.image hπ).isClosed
    rintro _ ⟨t, rfl⟩
    refine (PadicInt.denseRange_natCast (p := p)).induction_on (p := fun s => e (ofAdd s) ∈ π '' {δ | Ine V O δ}) (toAdd t) (c2.preimage (ec.comp continuous_ofAdd)) fun m => ⟨ν ^ m, ⟨hν.1.1, ?_⟩, (en m).symm⟩
    induction m with
    | zero => exact fun _ => Iff.rfl
    | succ m ih => exact fun z => by rw [pow_succ, AlgEquiv.mul_apply, ← ih, ← hν.1.2]
end
end ProPGrothendieck.AbsoluteGenusZero
