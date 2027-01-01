import AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.AbelianSchemes.PolarisedAbelianScheme
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.MultiplicationMap.JacobianDivisibilityOfPoints
namespace FermatProofs.S_GoodReductionJacobian_AbelianSchemePropertyBundle_exists_opens_dense_forall_mul_pow_inv_mul_pow_inv_notMem


p2m_open "CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra~schemeHomOverComp~schemeHomOverComp_coe GoodReductionJacobian CerednikDrinfeld.QM"

namespace NsmulPointEqPow

universe u

variable {R : Type u} [CommRing R] {A : Scheme.{u}} {f : A ⟶ Spec (CommRingCat.of R)}

theorem nsmulPt_eq_pow (L : RelativeGroupLaw R f) {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R))
    (n : ℕ) (P : SchemeHomOver t f) :
    nsmulPt L t n P = (letI := L.pointGroup t; P ^ n) := by
  let := L.pointGroup t
  induction n with
  | zero => rfl
  | succ n ih =>
      rw [pow_succ, ← ih]
      rfl

end NsmulPointEqPow

theorem solution
    (k : Type) [Field k] [IsAlgClosed k] {A : Scheme.{0}} (f : A ⟶ Spec (CommRingCat.of k))
    (L : RelativeGroupLaw k f) (hc : L.IsCommutative) (hA : AbelianSchemePropertyBundle k f)
    (Z : Set ↥A) (hZ : IsClosed Z)
    (u₀ : SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) f) (hu₀ : u₀.1.base (IsLocalRing.closedPoint k) ∉ Z)
    (b u : SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) f) (j c : ℕ) (hj : j ≠ 0) :
    ∃ U : A.Opens, Dense (U : Set ↥A) ∧
      ∀ x : SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) f, x.1.base (IsLocalRing.closedPoint k) ∈ U →
        (letI := L.pointGroup (𝟙 (Spec (CommRingCat.of k))); b * (x ^ j)⁻¹ * (u ^ c)⁻¹).1.base
          (IsLocalRing.closedPoint k) ∉ Z := by
  let grp1 : Group (SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) f) := L.pointGroup (𝟙 (Spec (CommRingCat.of k)))
  let grpA : Group (SchemeHomOver f f) := L.pointGroup f
  have : IsIntegral A := hA.isIntegral_of_field

  let cst : SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) f → SchemeHomOver f f :=
    fun y => GoodReductionJacobian.schemeHomOverComp f (Category.comp_id f) y
  let ΦP : SchemeHomOver f f := cst b * ((RelativeGroupLaw.idPoint (f := f)) ^ j)⁻¹ * ((cst u) ^ c)⁻¹
  let Φ : A ⟶ A := ΦP.1

  have heval : ∀ x : SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) f,
      x.1 ≫ Φ = (b * (x ^ j)⁻¹ * (u ^ c)⁻¹).1 := by
    intro x
    let φ : SchemeHomOver f f →* SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) f :=
      MonoidHom.mk' (fun P => GoodReductionJacobian.schemeHomOverComp x.1 x.2 P)
        (fun P Q => L.mul_natural f (𝟙 _) x.1 x.2 P Q)
    have hφ : ∀ P : SchemeHomOver f f, (φ P).1 = x.1 ≫ P.1 := fun P => rfl
    have hcst : ∀ y : SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) f, φ (cst y) = y := by
      intro y
      apply Subtype.ext
      rw [hφ]
      simp only [cst, GoodReductionJacobian.schemeHomOverComp_coe, ← Category.assoc, x.2, Category.id_comp]
    have hid : φ (RelativeGroupLaw.idPoint (f := f)) = x := by
      apply Subtype.ext
      rw [hφ]
      exact Category.comp_id _
    rw [← hφ ΦP]
    congr 1
    simp only [ΦP, map_mul, map_inv, map_pow, hcst, hid]

  have hZ' : IsClosed (Φ.base ⁻¹' Z) := hZ.preimage Φ.continuous
  let U : A.Opens := ⟨(Φ.base ⁻¹' Z)ᶜ, hZ'.isOpen_compl⟩
  have hmem : ∀ x : SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) f,
      x.1.base (IsLocalRing.closedPoint k) ∈ U ↔
        (b * (x ^ j)⁻¹ * (u ^ c)⁻¹).1.base (IsLocalRing.closedPoint k) ∉ Z := by
    intro x
    rw [← heval x, Scheme.Hom.comp_apply]
    rfl
  refine ⟨U, ?_, fun x hx => (hmem x).mp hx⟩

  obtain ⟨x₀, hx₀⟩ :=
    GoodReductionJacobian.AbelianSchemePropertyBundle.exists_nsmulPt_eq_of_isAlgClosed_of_isCommutative
      k L hc hA j hj ((u ^ c)⁻¹ * u₀⁻¹ * b)
  rw [NsmulPointEqPow.nsmulPt_eq_pow] at hx₀
  have hΦx₀ : b * (x₀ ^ j)⁻¹ * (u ^ c)⁻¹ = u₀ := by
    rw [hx₀]; group
  have hne : (U : Set ↥A).Nonempty := by
    refine ⟨x₀.1.base (IsLocalRing.closedPoint k), ?_⟩
    show x₀.1.base (IsLocalRing.closedPoint k) ∈ U
    rw [hmem x₀, hΦx₀]
    exact hu₀
  exact U.2.dense hne
end S_GoodReductionJacobian_AbelianSchemePropertyBundle_exists_opens_dense_forall_mul_pow_inv_mul_pow_inv_notMem
end FermatProofs
section


open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian

theorem GoodReductionJacobian.AbelianSchemePropertyBundle.exists_opens_dense_forall_mul_pow_inv_mul_pow_inv_notMem
    (k : Type) [Field k] [IsAlgClosed k] {A : Scheme.{0}} (f : A ⟶ Spec (CommRingCat.of k))
    (L : RelativeGroupLaw k f) (hc : L.IsCommutative) (hA : AbelianSchemePropertyBundle k f)
    (Z : Set ↥A) (hZ : IsClosed Z)
    (u₀ : SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) f) (hu₀ : u₀.1.base (IsLocalRing.closedPoint k) ∉ Z)
    (b u : SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) f) (j c : ℕ) (hj : j ≠ 0) :
    ∃ U : A.Opens, Dense (U : Set ↥A) ∧
      ∀ x : SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) f, x.1.base (IsLocalRing.closedPoint k) ∈ U →
        (letI := L.pointGroup (𝟙 (Spec (CommRingCat.of k))); b * (x ^ j)⁻¹ * (u ^ c)⁻¹).1.base
          (IsLocalRing.closedPoint k) ∉ Z := by p2m_exact_reverting @_root_.FermatProofs.S_GoodReductionJacobian_AbelianSchemePropertyBundle_exists_opens_dense_forall_mul_pow_inv_mul_pow_inv_notMem.solution
end
