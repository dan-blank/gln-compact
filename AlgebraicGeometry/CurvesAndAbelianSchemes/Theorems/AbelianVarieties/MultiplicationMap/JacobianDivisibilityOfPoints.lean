import AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.CerednikDrinfeld.FakeEllipticModuli
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.TorsionSubschemes.JacobianKernelRank
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.RelativeGroupLaw.JacobianRelativeDimensionOverLocalRing
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.MultiplicationMap.JacobianMultipleAsComposition

namespace FermatProofs.S_GoodReductionJacobian_AbelianSchemePropertyBundle_exists_nsmulPt_eq_of_isAlgClosed_of_isCommutative


open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian CerednikDrinfeld.QM

theorem solution
    (k : Type) [Field k] [IsAlgClosed k] {A : Scheme.{0}} {f : A ⟶ Spec (CommRingCat.of k)}
    (L : RelativeGroupLaw k f) (hc : L.IsCommutative) (hA : AbelianSchemePropertyBundle k f)
    (n : ℕ) (hn : n ≠ 0) (Q : SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) f) :
    ∃ P : SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) f,
      nsmulPt L (𝟙 (Spec (CommRingCat.of k))) n P = Q := by

  have : Smooth f := hA.smooth
  obtain ⟨g, hg⟩ := GoodReductionJacobian.RelativeGroupLaw.exists_smoothOfRelativeDimension_of_smooth_of_isLocalRing L
  have := hg

  obtain ⟨-, -, -, -, hsurj, -⟩ :=
    GoodReductionJacobian.RelativeGroupLaw.isFinite_schemeKerStr_and_finrank_eq_pow_and_finrank_schemeNsmul_eq_pow
      k f L hc hA g n hn

  have : LocallyOfFiniteType f := inferInstance
  have : JacobsonSpace ↥A := LocallyOfFiniteType.jacobsonSpace f

  set xQ : ↥A := Q.1 (IsLocalRing.closedPoint k) with hxQdef
  have hxQ : IsClosed ({xQ} : Set ↥A) := ((pointEquivClosedPoint f) ⟨Q.1, Q.2⟩).2
  set Z : Set ↥A := (L.schemeNsmul n) ⁻¹' {xQ} with hZ
  have hZc : IsClosed Z := hxQ.preimage (L.schemeNsmul n).continuous
  have hZne : Z.Nonempty := by
    obtain ⟨y, hy⟩ := hsurj xQ
    exact ⟨y, hy⟩
  obtain ⟨y, hyZ, hyc⟩ := nonempty_inter_closedPoints hZne hZc.isLocallyClosed

  have hP₁ := pointOfClosedPoint_comp f y hyc
  refine ⟨⟨pointOfClosedPoint f y hyc, hP₁⟩, ?_⟩
  have hcomp : pointOfClosedPoint f y hyc ≫ L.schemeNsmul n = Q.1 := by
    apply ext_of_apply_closedPoint_eq f
    · rw [Category.assoc, L.schemeNsmul_over, hP₁]
    · exact Q.2
    · rw [Scheme.Hom.comp_apply, pointOfClosedPoint_apply]
      exact hyZ

  have hbridge : ∀ (m : ℕ) (R : SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) f),
      nsmulPt L (𝟙 _) m R = L.nsmul (𝟙 _) m R := by
    intro m R
    induction m with
    | zero => rfl
    | succ m ih =>
      show L.mul _ (nsmulPt L _ m R) R = L.mul _ (L.nsmul _ m R) R
      rw [ih]
  apply Subtype.ext
  rw [hbridge, GoodReductionJacobian.RelativeGroupLaw.coe_nsmul_eq_comp_schemeNsmul]
  exact hcomp
end S_GoodReductionJacobian_AbelianSchemePropertyBundle_exists_nsmulPt_eq_of_isAlgClosed_of_isCommutative
end FermatProofs
section


open CategoryTheory AlgebraicGeometry NeronModelInfra GoodReductionJacobian CerednikDrinfeld.QM

theorem GoodReductionJacobian.AbelianSchemePropertyBundle.exists_nsmulPt_eq_of_isAlgClosed_of_isCommutative
    (k : Type) [Field k] [IsAlgClosed k] {A : Scheme.{0}} {f : A ⟶ Spec (CommRingCat.of k)}
    (L : RelativeGroupLaw k f) (hc : L.IsCommutative) (hA : AbelianSchemePropertyBundle k f)
    (n : ℕ) (hn : n ≠ 0) (Q : SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) f) :
    ∃ P : SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) f,
      nsmulPt L (𝟙 (Spec (CommRingCat.of k))) n P = Q := by p2m_exact_reverting @_root_.FermatProofs.S_GoodReductionJacobian_AbelianSchemePropertyBundle_exists_nsmulPt_eq_of_isAlgClosed_of_isCommutative.solution
end
