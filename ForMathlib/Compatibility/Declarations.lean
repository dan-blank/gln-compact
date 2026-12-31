module

public import Mathlib

public section

namespace MvPolynomial
universe u
variable {R : Type u} {σ : Type*} [CommSemiring R]

@[expose, reducible] def coeff (m : σ →₀ ℕ) (p : MvPolynomial σ R) : R :=
  @DFunLike.coe ((σ →₀ ℕ) →₀ R) _ _ _ (AddMonoidAlgebra.coeff p) m

end MvPolynomial

namespace MeasureTheory
variable {α β : Type*} {m0 : MeasurableSpace α} [MeasurableSpace β] {μ : Measure α}
variable [IsProbabilityMeasure μ]

set_option linter.unusedVariables false in
theorem Measure.isProbabilityMeasure_map {f : α → β} (hf : AEMeasurable f μ) :
    IsProbabilityMeasure (map f μ) := inferInstance

end MeasureTheory

@[deprecated (since := "2026-02-20")] alias continuous_add_left := continuous_const_add
@[deprecated (since := "2026-02-20")] alias continuous_add_right := continuous_add_const
@[to_additive existing, deprecated (since := "2026-02-20")]
alias continuous_mul_left := continuous_const_mul
@[to_additive existing, deprecated (since := "2026-02-20")]
alias continuous_mul_right := continuous_mul_const

namespace CompleteLattice
variable (α : Type*) [CompleteLattice α]

theorem isCompactElement_iff_le_of_directed_sSup_le (k : α) :
    IsCompactElement k ↔
      ∀ s : Set α, s.Nonempty → DirectedOn (· ≤ ·) s → k ≤ sSup s → ∃ x : α, x ∈ s ∧ k ≤ x :=
  _root_.isCompactElement_iff_le_of_directed_sSup_le k

theorem isCompactElement_iff_exists_le_sSup_of_le_sSup (k : α) :
    IsCompactElement k ↔ ∀ s : Set α, k ≤ sSup s → ∃ t : Finset α, ↑t ⊆ s ∧ k ≤ t.sup id :=
  _root_.isCompactElement_iff_exists_le_sSup_of_le_sSup k

theorem IsCompactElement.exists_finset_of_le_iSup {k : α} (hk : IsCompactElement k) {ι : Type*}
    (f : ι → α) (h : k ≤ ⨆ i, f i) : ∃ s : Finset ι, k ≤ ⨆ i ∈ s, f i :=
  _root_.IsCompactElement.exists_finset_of_le_iSup hk f h

@[expose] def IsSupClosedCompact : Prop :=
  ∀ (s : Set α) (_ : s.Nonempty), SupClosed s → sSup s ∈ s

theorem WellFoundedGT.isSupClosedCompact : WellFoundedGT α → IsSupClosedCompact α :=
  fun h => _root_.WellFoundedGT.isSupClosedCompact h

end CompleteLattice

section
variable {M : Type*} (A : Type*) [Monoid M] [AddMonoid A] [DistribMulAction M A]

@[expose, simps!, deprecated DistribSMul.toAddMonoidHom (since := "2026-01-07")]
def DistribMulAction.toAddMonoidHom (x : M) : A →+ A :=
  DistribSMul.toAddMonoidHom A x

end

namespace Ideal
universe u
variable {α : Type u} [Semiring α]

@[deprecated isPrime_bot (since := "2026-01-10")]
theorem bot_prime [Nontrivial α] [NoZeroDivisors α] : (⊥ : Ideal α).IsPrime := isPrime_bot

end Ideal

@[deprecated Std.Irrefl (since := "2026-01-07")]
abbrev IsIrrefl (α : Sort*) (r : α → α → Prop) : Prop := Std.Irrefl r

@[deprecated Std.Refl (since := "2026-01-08")]
abbrev IsRefl (α : Sort*) (r : α → α → Prop) : Prop := Std.Refl r

section
variable {α : Sort*} (r : α → α → Prop)

@[expose, deprecated Std.Total (since := "2026-02-10")]
def Total := ∀ x y, r x y ∨ r y x

end

namespace Nat
@[deprecated (since := "2025-08-04")]
alias Coprime.mul := Coprime.mul_left
end Nat

namespace Set
@[deprecated (since := "2026-01-30")] alias ncard_image_of_injOn := InjOn.ncard_image
end Set

section
open scoped ComplexOrder
variable {𝕜 : Type*} [RCLike 𝕜]
variable {n : Type*} [LinearOrder n] [WellFoundedLT n] [LocallyFiniteOrderBot n]
variable {S : Matrix n n 𝕜} [Fintype n] (hS : S.PosDef)

theorem LDL.lowerInv_triangular {i j : n} (hij : i < j) : LDL.lowerInv hS i j = 0 :=
  LDL.isLowerTriangular_lowerInv hS (i := i) (j := j) (by simpa using hij)

end

section
open IsLocalRing
variable {R : Type*} [CommRing R] [IsNoetherianRing R] [IsLocalRing R]

@[deprecated ringKrullDim_le_ringKrullDim_quotient_add_card (since := "2026-01-12")]
lemma ringKrullDim_le_ringKrullDim_add_card {S : Finset R}
    (hS : (S : Set R) ⊆ maximalIdeal R) :
    ringKrullDim R ≤ ringKrullDim (R ⧸ Ideal.span (SetLike.coe S)) + S.card := by
  apply ringKrullDim_le_ringKrullDim_quotient_add_card
  rwa [IsLocalRing.ringJacobson_eq_maximalIdeal]

end

namespace Cardinal
universe u
@[deprecated natCast_lt_aleph0 (since := "2026-01-21")]
theorem nat_lt_aleph0 (n : ℕ) : (n : Cardinal.{u}) < ℵ₀ := natCast_lt_aleph0
end Cardinal

@[expose] section
@[deprecated (since := "2026-01-07")] alias DistribMulAction.toLinearMap := DistribSMul.toLinearMap

namespace Finsupp
@[deprecated (since := "2026-01-03")] alias finsuppProdLEquiv := curryLinearEquiv
end Finsupp
end

@[deprecated (since := "2026-02-17")]
alias NormedAddCommGroup.tendsto_nhds_zero := NormedAddGroup.tendsto_nhds_zero

namespace AlgebraicGeometry
@[deprecated (since := "2026-02-05")]
alias IsFinite.finite_preimage_singleton := Scheme.Hom.finite_preimage_singleton
end AlgebraicGeometry

namespace Module
@[deprecated (since := "2026-02-14")] alias Projective.of_ringEquiv := Projective.of_equiv
end Module

section
variable (A : Type*) [CommRing A] [IsDomain A]

class IsDedekindDomainDvr : Prop extends IsNoetherian A A where
  is_dvr_at_nonzero_prime : ∀ P ≠ (⊥ : Ideal A), ∀ _ : P.IsPrime,
    IsDiscreteValuationRing (Localization.AtPrime P)

set_option linter.overlappingInstances false in
instance IsDedekindDomain.isDedekindDomainDvr [IsDedekindDomain A] : IsDedekindDomainDvr A where
  is_dvr_at_nonzero_prime := fun _ hP _ =>
    IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain A hP _

instance IsDedekindDomainDvr.isDedekindDomain [h : IsDedekindDomainDvr A] : IsDedekindDomain A :=
  isDedekindDomain_iff_isDiscreteValuationRing_atPrime.2
    ⟨h.toIsNoetherian, h.is_dvr_at_nonzero_prime⟩

end

namespace AlgHom
universe u v
variable {R : Type u} {A : Type v} [CommSemiring R] [Semiring A] [Algebra R A]

theorem End_toSemigroup_toMul_mul (φ₁ φ₂ : A →ₐ[R] A) : φ₁ * φ₂ = φ₁.comp φ₂ := rfl

end AlgHom

section
variable {R M : Type*} [Semiring R] [AddCommMonoid M] [Module R M]

instance wellFoundedGT [h : IsNoetherian R M] : WellFoundedGT (Submodule R M) :=
  IsNoetherian.wellFoundedGT

end

namespace Ordinal
@[deprecated mul_le_iff_le_div (since := "2026-02-27")]
theorem le_div {a b c : Ordinal} (c0 : c ≠ 0) : a ≤ b / c ↔ c * a ≤ b :=
  (mul_le_iff_le_div c0).symm
end Ordinal

section
open CategoryTheory MonoidalCategory
universe v u v₁ v₂ u₁ u₂

section
variable {C : Type*} [Category* C] {R : Cᵒᵖ ⥤ CommRingCat.{u}}

instance instCommRingCarrierObjOppositeRingCatCompCommRingCatForget₂RingHomCarrier (X : Cᵒᵖ) :
    CommRing ((R ⋙ forget₂ _ RingCat).obj X) :=
  inferInstanceAs (CommRing (R.obj X))

namespace PresheafOfModules

namespace Monoidal

variable (M₁ M₂ M₃ M₄ : PresheafOfModules.{u} (R ⋙ forget₂ _ _))

@[expose, reducible] noncomputable def tensorObj : PresheafOfModules (R ⋙ forget₂ _ _) :=
  PresheafOfModulesOfCommRing.Monoidal.tensorObj M₁ M₂

set_option backward.isDefEq.respectTransparency false in
@[simp] lemma tensorObj_obj (X : Cᵒᵖ) : (tensorObj M₁ M₂).obj X = M₁.obj X ⊗ M₂.obj X := rfl

variable {M₁ M₂ M₃ M₄}

set_option backward.isDefEq.respectTransparency false in
@[simp]
lemma tensorObj_map_tmul {X Y : Cᵒᵖ} (f : X ⟶ Y) (m₁ : M₁.obj X) (m₂ : M₂.obj X) :
    DFunLike.coe (α := (M₁.obj X ⊗ M₂.obj X :))
      (β := fun _ ↦ (ModuleCat.restrictScalars (R.map f).hom).obj (M₁.obj Y ⊗ M₂.obj Y))
      (ModuleCat.Hom.hom (R := ↑(R.obj X)) ((tensorObj M₁ M₂).map f)) (m₁ ⊗ₜ[R.obj X] m₂) =
    M₁.map f m₁ ⊗ₜ[R.obj Y] M₂.map f m₂ := rfl

@[expose, reducible] noncomputable def tensorHom (f : M₁ ⟶ M₂) (g : M₃ ⟶ M₄) :
    tensorObj M₁ M₃ ⟶ tensorObj M₂ M₄ :=
  PresheafOfModulesOfCommRing.Monoidal.tensorHom f g

set_option backward.isDefEq.respectTransparency false in
@[simp]
lemma tensorHom_app (f : M₁ ⟶ M₂) (g : M₃ ⟶ M₄) (X : Cᵒᵖ) :
    (tensorHom f g).app X = f.app X ⊗ₘ g.app X := rfl

end Monoidal

@[expose, reducible] noncomputable def monoidalCategory :
    MonoidalCategory (PresheafOfModules.{u} (R ⋙ forget₂ _ _)) :=
  PresheafOfModulesOfCommRing.monoidalCategory

@[expose, reducible] noncomputable def symmetricCategory :
    SymmetricCategory (PresheafOfModules.{u} (R ⋙ forget₂ _ _)) :=
  PresheafOfModulesOfCommRing.symmetricCategory

section
open BraidedCategory Monoidal
variable (M₁ M₂ M₃ M₄ : PresheafOfModules.{u} (R ⋙ forget₂ _ _))

lemma tensorObj_obj (X : Cᵒᵖ) :
    (M₁ ⊗ M₂).obj X =
      MonoidalCategory.tensorObj (C := ModuleCat (R.obj X)) (M₁.obj X) (M₂.obj X) := rfl

attribute [local simp] PresheafOfModules.tensorObj_obj

variable {M₂ M₃} in
@[simp]
lemma whiskerLeft_app (f : M₂ ⟶ M₃) (X : Cᵒᵖ) :
    dsimp% (M₁ ◁ f).app X = whiskerLeft (C := ModuleCat (R.obj X)) (M₁.obj X) (f.app X) :=
  rfl

variable {M₁ M₂} in
@[simp]
lemma whiskerRight_app (f : M₁ ⟶ M₂) (M₃ : PresheafOfModules.{u} (R ⋙ forget₂ _ _)) (X : Cᵒᵖ) :
    dsimp% (f ▷ M₃).app X = whiskerRight (C := ModuleCat (R.obj X)) (f.app X) (M₃.obj X) := rfl

variable {M₁ M₂ M₃ M₄} in
@[simp]
lemma tensorHom_app (f : M₁ ⟶ M₂) (g : M₃ ⟶ M₄) (X : Cᵒᵖ) :
    dsimp% (f ⊗ₘ g).app X =
      MonoidalCategory.tensorHom (C := ModuleCat (R.obj X)) (f.app X) (g.app X) := rfl

@[simp]
lemma leftUnitor_hom_app (X : Cᵒᵖ) :
    dsimp% (λ_ M₁).hom.app X = (leftUnitor (C := ModuleCat (R.obj X)) (M₁.obj X)).hom :=
  rfl

@[simp]
lemma leftUnitor_inv_app (X : Cᵒᵖ) :
    dsimp% (λ_ M₁).inv.app X = (leftUnitor (C := ModuleCat (R.obj X)) (M₁.obj X)).inv := by
  rfl

@[simp]
lemma rightUnitor_hom_app (X : Cᵒᵖ) :
    dsimp% (ρ_ M₁).hom.app X = (rightUnitor (C := ModuleCat (R.obj X)) (M₁.obj X)).hom :=
  rfl

@[simp]
lemma rightUnitor_inv_app (X : Cᵒᵖ) :
    dsimp% (ρ_ M₁).inv.app X = (rightUnitor (C := ModuleCat (R.obj X)) (M₁.obj X)).inv :=
  rfl

@[simp]
lemma associator_hom_app (X : Cᵒᵖ) :
    (α_ M₁ M₂ M₃).hom.app X =
      (associator (C := ModuleCat (R.obj X)) (M₁.obj X) (M₂.obj X) (M₃.obj X)).hom :=
  rfl

@[simp]
lemma associator_inv_app (X : Cᵒᵖ) :
    (α_ M₁ M₂ M₃).inv.app X =
      (associator (C := ModuleCat (R.obj X)) (M₁.obj X) (M₂.obj X) (M₃.obj X)).inv :=
  rfl

@[simp]
lemma braiding_hom_app (X : Cᵒᵖ) :
    dsimp% (braiding M₁ M₂).hom.app X =
      (braiding (C := ModuleCat (R.obj X)) (M₁.obj X) (M₂.obj X)).hom := by
  rfl

@[simp]
lemma braiding_inv_app (X : Cᵒᵖ) :
    dsimp% (braiding M₁ M₂).inv.app X =
      (braiding (C := ModuleCat (R.obj X)) (M₁.obj X) (M₂.obj X)).inv := rfl

end

end PresheafOfModules
end

namespace PresheafOfModules.DifferentialsConstruction
variable {D : Type u₂} [Category.{v₂} D] {S' R : Dᵒᵖ ⥤ CommRingCat.{u}} (φ' : S' ⟶ R)

@[expose, reducible] noncomputable def relativeDifferentials' :
    PresheafOfModules.{u} (R ⋙ forget₂ _ _) :=
  PresheafOfModulesOfCommRing.DifferentialsConstruction.relativeDifferentials' φ'

set_option backward.isDefEq.respectTransparency false in
@[simp]
lemma relativeDifferentials'_map_d {X Y : Dᵒᵖ} (f : X ⟶ Y) (x : R.obj X) :
    DFunLike.coe (α := CommRingCat.KaehlerDifferential (φ'.app X))
      (β := fun _ ↦ CommRingCat.KaehlerDifferential (φ'.app Y))
      (ModuleCat.Hom.hom (R := ↑(R.obj X)) ((relativeDifferentials' φ').map f))
        (CommRingCat.KaehlerDifferential.d x) =
        CommRingCat.KaehlerDifferential.d (R.map f x) :=
  PresheafOfModulesOfCommRing.DifferentialsConstruction.relativeDifferentials'_map_d φ' f x

end PresheafOfModules.DifferentialsConstruction
end

@[expose] section
namespace PresheafOfModules
@[reducible] alias Derivation := PresheafOfModulesOfCommRing.Derivation
@[reducible] alias Derivation.Universal := PresheafOfModulesOfCommRing.Derivation.Universal
@[reducible] alias Derivation.d := PresheafOfModulesOfCommRing.Derivation.d
@[reducible] alias Derivation.mk := PresheafOfModulesOfCommRing.Derivation.mk
@[reducible] alias Derivation.Universal.mk := PresheafOfModulesOfCommRing.Derivation.Universal.mk
@[reducible] alias Derivation.Universal.desc := PresheafOfModulesOfCommRing.Derivation.Universal.desc
@[reducible] alias Derivation'.mk := PresheafOfModulesOfCommRing.Derivation'.mk
@[reducible] alias Derivation'.app := PresheafOfModulesOfCommRing.Derivation'.app
@[reducible] alias Derivation'.Universal.mk := PresheafOfModulesOfCommRing.Derivation'.Universal.mk
alias Derivation.d_mul :=
  PresheafOfModulesOfCommRing.Derivation.d_mul
alias Derivation.ext :=
  PresheafOfModulesOfCommRing.Derivation.ext
alias Derivation.ext_iff :=
  PresheafOfModulesOfCommRing.Derivation.ext_iff
alias Derivation.Universal.fac :=
  PresheafOfModulesOfCommRing.Derivation.Universal.fac
alias HasDifferentials.mk :=
  PresheafOfModulesOfCommRing.HasDifferentials.mk
end PresheafOfModules
end

namespace CompatibilityTheory

section GoingUp
open _root_.Ideal
variable {R : Type*} [CommRing R]
variable {S : Type*} [CommRing S] {f : R →+* S} {I J : Ideal S}

theorem Ideal.comap_lt_comap_of_integral_mem_sdiff [Algebra R S] [hI : I.IsPrime] (hIJ : I ≤ J)
    {x : S} (mem : x ∈ (J : Set S) \ I) (integral : IsIntegral R x) :
    I.comap (algebraMap R S) < J.comap (algebraMap R S) :=
  under_lt_under_of_integral_mem_sdiff hIJ mem integral

theorem Ideal.isMaximal_of_isIntegral_of_isMaximal_comap [Algebra R S] [Algebra.IsIntegral R S]
    (I : Ideal S) [I.IsPrime] (hI : IsMaximal (I.comap (algebraMap R S))) : IsMaximal I :=
  isMaximal_of_isIntegral_of_isMaximal_under I hI

variable [Algebra R S]

theorem Ideal.comap_ne_bot_of_algebraic_mem [IsDomain S] {x : S} (x_ne_zero : x ≠ 0)
    (x_mem : x ∈ I) (hx : IsAlgebraic R x) : I.comap (algebraMap R S) ≠ ⊥ :=
  under_ne_bot_of_algebraic_mem x_ne_zero x_mem hx

theorem Ideal.comap_ne_bot_of_integral_mem [Nontrivial R] [IsDomain S] {x : S} (x_ne_zero : x ≠ 0)
    (x_mem : x ∈ I) (hx : IsIntegral R x) : I.comap (algebraMap R S) ≠ ⊥ :=
  under_ne_bot_of_integral_mem x_ne_zero x_mem hx

theorem Ideal.eq_bot_of_comap_eq_bot [Nontrivial R] [IsDomain S] [Algebra.IsIntegral R S]
    (hI : I.comap (algebraMap R S) = ⊥) : I = ⊥ :=
  eq_bot_of_under_eq_bot hI

theorem Ideal.isMaximal_comap_of_isIntegral_of_isMaximal [Algebra.IsIntegral R S] (I : Ideal S)
    [hI : I.IsMaximal] : IsMaximal (I.comap (algebraMap R S)) :=
  isMaximal_under_of_isIntegral_of_isMaximal I

section
variable {A : Type*} [CommRing A] [Algebra R A] [Algebra.IsIntegral R A]

theorem Ideal.IsIntegral.comap_lt_comap {I J : Ideal A} [I.IsPrime] (I_lt_J : I < J) :
    I.comap (algebraMap R A) < J.comap (algebraMap R A) :=
  _root_.Ideal.IsIntegral.under_lt_under I_lt_J

variable [IsDomain A]

end

theorem Ideal.exists_ideal_over_prime_of_isIntegral_of_isDomain [IsDomain S]
    [Algebra.IsIntegral R S] (P : Ideal R)
    [IsPrime P] (hP : RingHom.ker (algebraMap R S) ≤ P) :
    ∃ Q : Ideal S, IsPrime Q ∧ Q.comap (algebraMap R S) = P :=
  _root_.Ideal.exists_ideal_over_prime_of_isIntegral_of_isDomain P hP

theorem Ideal.exists_ideal_over_prime_of_isIntegral [Algebra.IsIntegral R S] (P : Ideal R)
    [IsPrime P] (I : Ideal S) (hIP : I.comap (algebraMap R S) ≤ P) :
    ∃ Q ≥ I, IsPrime Q ∧ Q.comap (algebraMap R S) = P :=
  _root_.Ideal.exists_ideal_over_prime_of_isIntegral P I hIP

theorem Ideal.exists_ideal_over_maximal_of_isIntegral [Algebra.IsIntegral R S]
    (P : Ideal R) [P_max : IsMaximal P] (hP : RingHom.ker (algebraMap R S) ≤ P) :
    ∃ Q : Ideal S, IsMaximal Q ∧ Q.comap (algebraMap R S) = P :=
  _root_.Ideal.exists_ideal_over_maximal_of_isIntegral P hP

end GoingUp

section
variable {α δ : Type*} {X : δ → Type*} [MeasurableSpace α] [∀ a, MeasurableSpace (X a)]

theorem measurable_pi_lambda (f : α → ∀ a, X a) (hf : ∀ a, Measurable fun c => f c a) :
    Measurable f :=
  measurable_pi_iff.mpr hf

end

section
open _root_.DoubleCoset
variable {G : Type*} [Group G]

lemma DoubleCoset.eq (H K : Subgroup G) (a b : G) :
    mk H K a = mk H K b ↔ ∃ h ∈ H, ∃ k ∈ K, b = h * a * k :=
  _root_.DoubleCoset.eq

lemma DoubleCoset.out_eq' (H K : Subgroup G) (q : _root_.DoubleCoset.Quotient ↑H ↑K) :
    mk H K q.out = q :=
  _root_.DoubleCoset.out_eq' q

lemma DoubleCoset.mk_out_eq_mul (H K : Subgroup G) (g : G) :
    ∃ h k : G, h ∈ H ∧ k ∈ K ∧
      (mk H K g : _root_.DoubleCoset.Quotient ↑H ↑K).out = h * g * k := by
  obtain ⟨h, hh, k, hk, e⟩ := _root_.DoubleCoset.mk_out_eq_mul H K g
  exact ⟨h, k, hh, hk, e⟩

end

section
variable {σ : Type*} (R : Type*) [CommSemiring R]

@[expose, reducible] noncomputable def MvPowerSeries.pderiv (i : σ) :
    Derivation R (MvPowerSeries σ R) (MvPowerSeries σ R) :=
  _root_.MvPowerSeries.pderiv i

end

section
variable {R A B : Type*} [CommRing R] [CommRing A] [Ring B] [Algebra R A] [Algebra R B]

theorem isIntegral_algebraMap_iff [Algebra A B] [IsScalarTower R A B] {x : A}
    (hAB : Function.Injective (algebraMap A B)) :
    IsIntegral R (algebraMap A B x) ↔ IsIntegral R x :=
  isIntegral_algHom_iff (IsScalarTower.toAlgHom R A B) hAB

end

section
variable {𝕜 𝕜' : Type*} [NontriviallyNormedField 𝕜] [NontriviallyNormedField 𝕜']
  [NormedAlgebra 𝕜 𝕜']

theorem logDeriv_mul {f g : 𝕜 → 𝕜'} (x : 𝕜) (hf : f x ≠ 0) (hg : g x ≠ 0)
    (hdf : DifferentiableAt 𝕜 f x) (hdg : DifferentiableAt 𝕜 g x) :
      logDeriv (fun z => f z * g z) x = logDeriv f x + logDeriv g x :=
  logDeriv_fun_mul x hf hg hdf hdg

theorem logDeriv_div {f g : 𝕜 → 𝕜'} (x : 𝕜) (hf : f x ≠ 0) (hg : g x ≠ 0)
    (hdf : DifferentiableAt 𝕜 f x) (hdg : DifferentiableAt 𝕜 g x) :
    logDeriv (fun z => f z / g z) x = logDeriv f x - logDeriv g x :=
  logDeriv_fun_div x hf hg hdf hdg

theorem logDeriv_prod {ι : Type*} {s : Finset ι} {f : ι → 𝕜 → 𝕜'} {x : 𝕜}
    (hf : ∀ i ∈ s, f i x ≠ 0) (hd : ∀ i ∈ s, DifferentiableAt 𝕜 (f i) x) :
    logDeriv (∏ i ∈ s, f i ·) x = ∑ i ∈ s, logDeriv (f i) x :=
  logDeriv_fun_prod hf hd

end

section
open scoped _root_.TensorProduct
variable {R : Type*} [CommSemiring R] {M N : Type*} [AddCommMonoid M] [AddCommMonoid N]
  [Module R M] [Module R N]

set_option linter.unusedVariables false in
@[elab_as_elim, induction_eliminator]
protected theorem TensorProduct.induction_on {motive : M ⊗[R] N → Prop} (z : M ⊗[R] N)
    (zero : motive 0)
    (tmul : ∀ x y, motive <| x ⊗ₜ[R] y)
    (add : ∀ x y, motive x → motive y → motive (x + y)) : motive z :=
  _root_.TensorProduct.inductionOn z tmul add

end

section
open _root_.CategoryTheory _root_.CategoryTheory.Limits
universe w v u
variable {C : Type u} [Category.{v} C]

theorem CategoryTheory.Limits.zero_comp [HasZeroMorphisms C] {X : C} {Y Z : C} {f : Y ⟶ Z} :
    (0 : X ⟶ Y) ≫ f = (0 : X ⟶ Z) :=
  HasZeroMorphisms.zero_comp X f

@[reassoc]
theorem CategoryTheory.Limits.Sigma.ι_desc {β : Type w} {f : β → C} [HasCoproduct f] {P : C}
    (p : ∀ b, f b ⟶ P) (b : β) : Sigma.ι f b ≫ Sigma.desc p = p b :=
  Sigma.ι_comp_desc p b

@[reassoc]
theorem CategoryTheory.Limits.Pi.lift_π {β : Type w} {f : β → C} [HasProduct f] {P : C}
    (p : ∀ b, P ⟶ f b) (b : β) : Pi.lift p ≫ Pi.π f b = p b :=
  Pi.lift_comp_π p b

end

instance (priority := 50) infinite_of_isDedekindDomain_of_free {S : Type*} [CommRing S]
    [IsDedekindDomain S] [Module.Free ℤ S] : Infinite S :=
  Module.Free.infinite ℤ S

section
open _root_.Ideal
variable {R S : Type*} [CommRing R] [CommRing S] [Algebra R S] (p : Ideal R) (q : Ideal S)

theorem Ideal.absNorm_pow_inertiaDeg [Module.Finite R S] [q.IsPrime] [q.LiesOver p]
    [IsDedekindDomain R] [IsDedekindDomain S] [Module.Free ℤ R] [Module.Free ℤ S] :
    p.absNorm ^ q.inertiaDeg R = q.absNorm :=
  _root_.Ideal.absNorm_pow_inertiaDeg p q

end

end CompatibilityTheory

namespace CompatibilityTheory

@[expose, reducible] noncomputable def PowerSeries.derivative (R : Type*) [CommSemiring R] :
    Derivation R (PowerSeries R) (PowerSeries R) :=
  _root_.PowerSeries.derivative

@[expose, reducible] noncomputable def AdicCompletion.map {R : Type*} [CommRing R] (I : Ideal R)
    {M : Type*} [AddCommGroup M] [Module R M] {N : Type*} [AddCommGroup N] [Module R N]
    (f : M →ₗ[R] N) : AdicCompletion I M →ₗ[AdicCompletion I R] AdicCompletion I N :=
  _root_.AdicCompletion.map I f

@[expose, simps! apply symm_apply]
def Equiv.setCongr {α : Type*} {s t : Set α} (h : s = t) : s ≃ t :=
  Equiv.subtypeEquivProp <| h ▸ rfl

set_option linter.unusedVariables false in
@[expose, reducible, nolint unusedArguments] noncomputable def seminormFromConst {R : Type*}
    [CommRing R] {c : R} {f : RingSeminorm R} (hf1 : f 1 ≤ 1) (hc : f c ≠ 0) (hpm : IsPowMul f) :
    RingSeminorm R :=
  _root_.seminormFromConst hc hpm

theorem List.TFAE.out {l : List Prop} (h : List.TFAE l) (n₁ n₂ : Nat) {a b : Prop}
    (h₁ : l[n₁]? = some a := by rfl) (h₂ : l[n₂]? = some b := by rfl) : a ↔ b :=
  h _ (List.mem_of_getElem? h₁) _ (List.mem_of_getElem? h₂)

end CompatibilityTheory

section
set_option linter.unusedVariables false
set_option linter.deprecated false
set_option linter.overlappingInstances false

theorem CompatibilityTheory.Finset.prod_le_prod.{u_1, u_2} {ι : Type u_1} {R : Type u_2} [CommMonoidWithZero R] [Preorder R] [ZeroLEOneClass R] [PosMulMono R] {f g : ι → R} {s : Finset ι} (h0 : ∀ i ∈ s, (0 : R) ≤ f i) (h1 : ∀ i ∈ s, f i ≤ g i) : ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  apply _root_.Finset.prod_le_prod₀ <;> assumption

theorem CompatibilityTheory.mul_le_one'.{u_1} {α : Type u_1} [MulOneClass α] [Preorder α] [MulLeftMono α] {a b : α} (ha : a ≤ (1 : α)) (hb : b ≤ (1 : α)) : a * b ≤ (1 : α) := by
  apply _root_.mul_le_one' <;> assumption

theorem CompatibilityTheory.Finset.prod_le_one.{u_1, u_2} {ι : Type u_1} {R : Type u_2} [CommMonoidWithZero R] [Preorder R] [ZeroLEOneClass R] [PosMulMono R] {f : ι → R} {s : Finset ι} (h0 : ∀ i ∈ s, (0 : R) ≤ f i) (h1 : ∀ i ∈ s, f i ≤ (1 : R)) : ∏ i ∈ s, f i ≤ (1 : R) := by
  apply _root_.Finset.prod_le_one₀ <;> assumption

theorem CompatibilityTheory.dite_true.{u} {α : Sort u} {t : True → α} {e : ¬True → α} : dite True t e = t True.intro := by
  apply _root_.dite_true

theorem CompatibilityTheory.lt_add_of_pos_right.{u_1} {α : Type u_1} [AddZeroClass α] [LT α] [AddLeftStrictMono α] (a : α) {b : α} (h : (0 : α) < b) : a < a + b := by
  apply _root_.lt_add_of_pos_right; assumption

theorem CompatibilityTheory.dite_false.{u} {α : Sort u} {t : False → α} {e : ¬False → α} : dite False t e = e not_false := by
  apply _root_.dite_false

theorem CompatibilityTheory.Finsupp.mapDomain_apply.{u_1, u_2, u_5} {α : Type u_1} {β : Type u_2} {M : Type u_5} [AddCommMonoid M] {f : α → β} (hf : Function.Injective f) (x : α →₀ M) (a : α) : (Finsupp.mapDomain f x : β → M) (f a) = (x : α → M) a := by
  simp_all

theorem CompatibilityTheory.add_pos.{u_1} {α : Type u_1} [AddZeroClass α] [Preorder α] [AddLeftStrictMono α] {a b : α} (ha : (0 : α) < a) (hb : (0 : α) < b) : (0 : α) < a + b := by
  apply _root_.add_pos <;> assumption

theorem CompatibilityTheory.add_pos_of_pos_of_nonneg.{u_1} {α : Type u_1} [AddZeroClass α] [Preorder α] [AddLeftMono α] {a b : α} (ha : (0 : α) < a) (hb : (0 : α) ≤ b) : (0 : α) < a + b := by
  apply _root_.add_pos_of_pos_of_nonneg <;> assumption

@[simp 1100] theorem CompatibilityTheory.MvPolynomial.coeff_zero.{u, u_1} {R : Type u} {σ : Type u_1} [CommSemiring R] (m : σ →₀ ℕ) : MvPolynomial.coeff m (0 : MvPolynomial σ R) = (0 : R) := by
  rfl

theorem CompatibilityTheory.add_pos_of_nonneg_of_pos.{u_1} {α : Type u_1} [AddZeroClass α] [Preorder α] [AddLeftStrictMono α] {a b : α} (ha : (0 : α) ≤ a) (hb : (0 : α) < b) : (0 : α) < a + b := by
  apply _root_.add_pos_of_nonneg_of_pos <;> assumption

theorem CompatibilityTheory.add_nonpos.{u_1} {α : Type u_1} [AddZeroClass α] [Preorder α] [AddLeftMono α] {a b : α} (ha : a ≤ (0 : α)) (hb : b ≤ (0 : α)) : a + b ≤ (0 : α) := by
  apply _root_.add_nonpos <;> assumption

theorem CompatibilityTheory.MeasureTheory.Measure.sum_apply.{u_1, u_5} {α : Type u_1} {ι : Type u_5} {m0 : MeasurableSpace α} (f : ι → MeasureTheory.Measure α) {s : Set α} (hs : MeasurableSet s) : (MeasureTheory.Measure.sum f : Set α → ENNReal) s = ∑' (i : ι), (f i : Set α → ENNReal) s := by
  apply _root_.MeasureTheory.Measure.sum_apply; assumption

theorem CompatibilityTheory.add_lt_add_iff_left.{u_1} {α : Type u_1} [Add α] [LT α] [AddLeftStrictMono α] [AddLeftReflectLT α] (a : α) {b c : α} : a + b < a + c ↔ b < c := by
  apply _root_.add_lt_add_iff_left

theorem CompatibilityTheory.MeasureTheory.eLpNorm_sum_le.{u_1, u_4, u_5} {α : Type u_1} {ε' : Type u_4} {m : MeasurableSpace α} [TopologicalSpace ε'] [ESeminormedAddCommMonoid ε'] {p : ENNReal} {μ : MeasureTheory.Measure α} [ContinuousAdd ε'] {ι : Type u_5} {f : ι → α → ε'} {s : Finset ι} (hfs : ∀ i ∈ s, MeasureTheory.AEStronglyMeasurable (f i) μ) (hp1 : (1 : ENNReal) ≤ p) : MeasureTheory.eLpNorm (∑ i ∈ s, f i) p μ ≤ ∑ i ∈ s, MeasureTheory.eLpNorm (f i) p μ := by
  apply _root_.MeasureTheory.eLpNorm_sum_le; assumption

theorem CompatibilityTheory.lt_add_of_pos_left.{u_1} {α : Type u_1} [AddZeroClass α] [LT α] [AddRightStrictMono α] (a : α) {b : α} (h : (0 : α) < b) : a < b + a := by
  apply _root_.lt_add_of_pos_left; assumption

theorem CompatibilityTheory.IsRightUniformAddGroup.completeSpace_of_weaklyLocallyCompactSpace.{u_3} {G : Type u_3} [AddGroup G] [UniformSpace G] [IsRightUniformAddGroup G] [WeaklyLocallyCompactSpace G] : CompleteSpace G := by
  apply _root_.IsRightUniformAddGroup.completeSpace_of_weaklyLocallyCompactSpace

theorem CompatibilityTheory.MeasureTheory.eLpNorm_sub_le.{u_1, u_2} {α : Type u_1} {E : Type u_2} {m : MeasurableSpace α} [NormedAddCommGroup E] {p : ENNReal} {μ : MeasureTheory.Measure α} {f g : α → E} (hf : MeasureTheory.AEStronglyMeasurable f μ) (hg : MeasureTheory.AEStronglyMeasurable g μ) (hp : (1 : ENNReal) ≤ p) : MeasureTheory.eLpNorm (f - g) p μ ≤ MeasureTheory.eLpNorm f p μ + MeasureTheory.eLpNorm g p μ := by
  apply _root_.MeasureTheory.eLpNorm_sub_le; assumption

theorem CompatibilityTheory.rescale_to_shell.{u_3, u_10} {𝕜 : Type u_3} {F : Type u_10} [NormedField 𝕜] [NormedAddCommGroup F] [NormedSpace 𝕜 F] {c : 𝕜} (hc : (1 : ℝ) < ‖c‖) {ε : ℝ} (εpos : (0 : ℝ) < ε) {x : F} (hx : x ≠ (0 : F)) : ∃ (d : 𝕜), d ≠ (0 : 𝕜) ∧ ‖d • x‖ < ε ∧ ε / ‖c‖ ≤ ‖d • x‖ ∧ ‖d‖⁻¹ ≤ ε⁻¹ * ‖c‖ * ‖x‖ := by
  apply _root_.rescale_to_shell <;> assumption

theorem CompatibilityTheory.le_add_iff_nonneg_left.{u_1} {α : Type u_1} [AddZeroClass α] [LE α] [AddRightMono α] [AddRightReflectLE α] (a : α) {b : α} : a ≤ b + a ↔ (0 : α) ≤ b := by
  apply _root_.le_add_iff_nonneg_left

theorem CompatibilityTheory.MeasureTheory.eLpNorm_eq_zero_iff.{u_1, u_7} {α : Type u_1} {m0 : MeasurableSpace α} {p : ENNReal} {μ : MeasureTheory.Measure α} {ε : Type u_7} [TopologicalSpace ε] [ENormedAddMonoid ε] {f : α → ε} (hf : MeasureTheory.AEStronglyMeasurable f μ) (h0 : p ≠ (0 : ENNReal)) : MeasureTheory.eLpNorm f p μ = (0 : ENNReal) ↔ f =ᵐ[μ] (0 : α → ε) := by
  apply _root_.MeasureTheory.eLpNorm_eq_zero_iff; assumption

theorem CompatibilityTheory.Localization.AtPrime.IsLiesOverAlgebra.algebraMap_eq.{u_4, u_5} {A : Type u_4} {B : Type u_5} {inst__ : CommSemiring A} {inst_1_ : CommSemiring B} {inst_2_ : Algebra A B} {p : Ideal A} {inst_3_ : Ideal.IsPrime p} {P : Ideal B} {inst_4_ : Ideal.IsPrime P} {inst_5_ : Ideal.LiesOver P p} {inst_6_ : Algebra (Localization.AtPrime p) (Localization.AtPrime P)} [self : Localization.AtPrime.IsLiesOverAlgebra p P] : Algebra.algebraMap (Localization.AtPrime p) (Localization.AtPrime P) = Localization.localRingHom p P (Algebra.algebraMap A B) Ideal.LiesOver.over := by
  apply _root_.Localization.AtPrime.IsLiesOverAlgebra.algebraMap_eq

theorem CompatibilityTheory.MeasureTheory.eLpNorm_smul_le_mul_eLpNorm.{u_1, u_2, u_3} {𝕜 : Type u_1} {α : Type u_2} {E : Type u_3} {m : MeasurableSpace α} {μ : MeasureTheory.Measure α} [NormedRing 𝕜] [NormedAddCommGroup E] [MulActionWithZero 𝕜 E] [IsBoundedSMul 𝕜 E] {p q r : ENNReal} {f : α → E} (hf : MeasureTheory.AEStronglyMeasurable f μ) {φ : α → 𝕜} (hφ : MeasureTheory.AEStronglyMeasurable φ μ) [hpqr : ENNReal.HolderTriple p q r] : MeasureTheory.eLpNorm (φ • f) r μ ≤ MeasureTheory.eLpNorm φ p μ * MeasureTheory.eLpNorm f q μ := by
  apply _root_.MeasureTheory.eLpNorm_smul_le_mul_eLpNorm <;> assumption

theorem CompatibilityTheory.IsNonarchimedean.add_eq_left_of_lt.{u_1, u_2, u_3} {R : Type u_1} [Semiring R] [LinearOrder R] {F : Type u_2} {α : Type u_3} [AddGroup α] [FunLike F α R] [AddGroupSeminormClass F α R] {f : F} (hna : IsNonarchimedean (⇑f : α → R)) {x y : α} (h_lt : (f : α → R) y < (f : α → R) x) : (f : α → R) (x + y) = (f : α → R) x := by
  apply _root_.IsNonarchimedean.add_eq_left_of_lt <;> (first | assumption | infer_instance | simp_all)

theorem CompatibilityTheory.IsNonarchimedean.apply_intCast_le_one.{u_1, u_2, u_3} {R : Type u_1} [Semiring R] [LinearOrder R] [IsStrictOrderedRing R] {F : Type u_2} {α : Type u_3} [AddGroupWithOne α] [FunLike F α R] [AddGroupSeminormClass F α R] [OneHomClass F α R] {f : F} (hna : IsNonarchimedean (⇑f : α → R)) {n : ℤ} : (f : α → R) (↑n : α) ≤ (1 : R) := by
  apply _root_.IsNonarchimedean.apply_intCast_le_one <;> (first | assumption | infer_instance | simp_all)

theorem CompatibilityTheory.aemeasurable_pi_lambda.{u_1, u_6, u_7} {α : Type u_1} {m : MeasurableSpace α} {μ : MeasureTheory.Measure α} {δ : Type u_6} {X : δ → Type u_7} {mX : (a : δ) → MeasurableSpace (X a)} [Countable δ] (f : α → (a : δ) → X a) (hf : ∀ (a : δ), AEMeasurable (fun (c : α) => f c a) μ) : AEMeasurable f μ := by
  apply _root_.aemeasurable_pi_lambda; assumption

theorem CompatibilityTheory.multiplicity_of_one_right.{u_1} {α : Type u_1} [CommMonoid α] {a : α} (ha : ¬IsUnit a) : multiplicity a (1 : α) = (0 : ℕ) := by
  apply _root_.multiplicity_of_one_right

theorem CompatibilityTheory.IsNonarchimedean.add_eq_right_of_lt.{u_1, u_2, u_3} {R : Type u_1} [Semiring R] [LinearOrder R] {F : Type u_2} {α : Type u_3} [AddGroup α] [FunLike F α R] [AddGroupSeminormClass F α R] {f : F} (hna : IsNonarchimedean (⇑f : α → R)) {x y : α} (h_lt : (f : α → R) x < (f : α → R) y) : (f : α → R) (x + y) = (f : α → R) y := by
  apply _root_.IsNonarchimedean.add_eq_right_of_lt <;> (first | assumption | infer_instance | simp_all)

theorem CompatibilityTheory.seminormFromConst_isNonarchimedean.{u_1} {R : Type u_1} [CommRing R] {c : R} {f : RingSeminorm R} (hf1 : (f : R → ℝ) (1 : R) ≤ (1 : ℝ)) (hc : (f : R → ℝ) c ≠ (0 : ℝ)) (hpm : IsPowMul (⇑f : R → ℝ)) (hna : IsNonarchimedean (⇑f : R → ℝ)) : IsNonarchimedean (seminormFromConst' c f) := by
  apply _root_.seminormFromConst_isNonarchimedean <;> assumption

theorem CompatibilityTheory.seminormFromConst_const_mul.{u_1} {R : Type u_1} [CommRing R] {c : R} {f : RingSeminorm R} (hf1 : (f : R → ℝ) (1 : R) ≤ (1 : ℝ)) (hc : (f : R → ℝ) c ≠ (0 : ℝ)) (hpm : IsPowMul (⇑f : R → ℝ)) (x : R) : seminormFromConst' c f (c * x) = seminormFromConst' c f c * seminormFromConst' c f x := by
  apply _root_.seminormFromConst_const_mul <;> assumption

theorem CompatibilityTheory.seminormFromConst_le_seminorm.{u_1} {R : Type u_1} [CommRing R] {c : R} {f : RingSeminorm R} (hf1 : (f : R → ℝ) (1 : R) ≤ (1 : ℝ)) (hc : (f : R → ℝ) c ≠ (0 : ℝ)) (hpm : IsPowMul (⇑f : R → ℝ)) (x : R) : seminormFromConst' c f x ≤ (f : R → ℝ) x := by
  apply _root_.seminormFromConst_le_seminorm <;> assumption

theorem CompatibilityTheory.seminormFromConst_one.{u_1} {R : Type u_1} [CommRing R] {c : R} {f : RingSeminorm R} (hf1 : (f : R → ℝ) (1 : R) ≤ (1 : ℝ)) (hc : (f : R → ℝ) c ≠ (0 : ℝ)) (hpm : IsPowMul (⇑f : R → ℝ)) : seminormFromConst' c f (1 : R) = (1 : ℝ) := by
  apply _root_.seminormFromConst_one <;> assumption

theorem CompatibilityTheory.AddEquiv.linearEquiv_apply.{u_2, u_3, u_4} {α : Type u_2} {β : Type u_3} (A : Type u_4) [Semiring A] [AddCommMonoid α] [AddCommMonoid β] [Module A β] (e : α ≃+ β) (a__ : α) : (AddEquiv.linearEquiv A e : α → β) a__ = Equiv.toFun (AddEquiv.toEquiv e) a__ := by
  apply _root_.AddEquiv.linearEquiv_apply

theorem CompatibilityTheory.AddEquiv.linearEquiv_symm_apply.{u_2, u_3, u_4} {α : Type u_2} {β : Type u_3} (A : Type u_4) [Semiring A] [AddCommMonoid α] [AddCommMonoid β] [Module A β] (e : α ≃+ β) (a__ : β) : (LinearEquiv.symm (AddEquiv.linearEquiv A e) : β → α) a__ = Equiv.invFun (AddEquiv.toEquiv e) a__ := by
  apply _root_.AddEquiv.linearEquiv_symm_apply

theorem CompatibilityTheory.FiniteMultiplicity.one_right.{u_1} {α : Type u_1} [Monoid α] {a : α} (ha : FiniteMultiplicity a (1 : α)) : multiplicity a (1 : α) = (0 : ℕ) := by
  apply _root_.FiniteMultiplicity.one_right

theorem CompatibilityTheory.SimpleGraph.map_le_iff_le_comap.{u_1, u_2} {V : Type u_1} {W : Type u_2} (f : V ↪ W) (G : SimpleGraph V) (G' : SimpleGraph W) : SimpleGraph.map (⇑f : V → W) G ≤ G' ↔ G ≤ SimpleGraph.comap (⇑f : V → W) G' := by
  apply _root_.SimpleGraph.map_le_iff_le_comap

theorem CompatibilityTheory.MvPolynomial.constantCoeff_eq.{u, u_1} {R : Type u} {σ : Type u_1} [CommSemiring R] : (⇑MvPolynomial.constantCoeff : MvPolynomial σ R → R) = MvPolynomial.coeff (0 : σ →₀ ℕ) := by
  ext; apply _root_.MvPolynomial.constantCoeff_eq

theorem CompatibilityTheory.exteriorPower.finrank_eq.{u_1, u_3} (R : Type u_1) {M : Type u_3} (n : ℕ) [CommRing R] [AddCommGroup M] [Module R M] [Nontrivial R] [Module.Free R M] [Module.Finite R M] : Module.finrank R ↥(⋀[R]^n M) = Nat.choose (Module.finrank R M) n := by
  apply _root_.exteriorPower.finrank_eq

theorem CompatibilityTheory.ContinuousLinearMap.le_def.{u_1, u_2} {𝕜 : Type u_1} {E : Type u_2} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] (f g : E →L[𝕜] E) : f ≤ g ↔ ContinuousLinearMap.IsPositive (g - f) := by
  apply _root_.ContinuousLinearMap.le_def

theorem CompatibilityTheory.ContinuousLinearMap.coe_le_coe_iff.{u_1, u_2} {𝕜 : Type u_1} {E : Type u_2} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] (f g : E →L[𝕜] E) : (↑f : E →ₗ[𝕜] E) ≤ (↑g : E →ₗ[𝕜] E) ↔ f ≤ g := by
  apply _root_.ContinuousLinearMap.coe_le_coe_iff

theorem CompatibilityTheory.LinearMap.le_def.{u_1, u_2} {𝕜 : Type u_1} {E : Type u_2} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] (f g : E →ₗ[𝕜] E) : f ≤ g ↔ LinearMap.IsPositive (g - f) := by
  apply _root_.LinearMap.le_def

theorem CompatibilityTheory.CategoryTheory.Limits.zero_app.{v, v', u, u'} {C : Type u} [CategoryTheory.Category.{v, u} C] (D : Type u') [CategoryTheory.Category.{v', u'} D] [CategoryTheory.Limits.HasZeroMorphisms D] (F G : CategoryTheory.Functor C D) (j : C) : CategoryTheory.NatTrans.app (0 : F ⟶ G) j = (0 : CategoryTheory.Functor.obj F j ⟶ CategoryTheory.Functor.obj G j) := by
  apply _root_.CategoryTheory.Limits.zero_app

protected theorem CompatibilityTheory.MeasureTheory.UnifIntegrable.sub.{u_1, u_2, u_3} {α : Type u_1} {β : Type u_2} {ι : Type u_3} {m : MeasurableSpace α} {μ : MeasureTheory.Measure α} [NormedAddCommGroup β] {f g : ι → α → β} {p : ENNReal} (hf : MeasureTheory.UnifIntegrable f p μ) (hg : MeasureTheory.UnifIntegrable g p μ) (hp : (1 : ENNReal) ≤ p) (hf_meas : ∀ (i : ι), MeasureTheory.AEStronglyMeasurable (f i) μ) (hg_meas : ∀ (i : ι), MeasureTheory.AEStronglyMeasurable (g i) μ) : MeasureTheory.UnifIntegrable (f - g) p μ := by
  apply _root_.MeasureTheory.UnifIntegrable.sub <;> assumption

protected theorem CompatibilityTheory.MeasureTheory.UnifIntegrable.add.{u_1, u_2, u_3} {α : Type u_1} {β : Type u_2} {ι : Type u_3} {m : MeasurableSpace α} {μ : MeasureTheory.Measure α} [NormedAddCommGroup β] {f g : ι → α → β} {p : ENNReal} (hf : MeasureTheory.UnifIntegrable f p μ) (hg : MeasureTheory.UnifIntegrable g p μ) (hp : (1 : ENNReal) ≤ p) (hf_meas : ∀ (i : ι), MeasureTheory.AEStronglyMeasurable (f i) μ) (hg_meas : ∀ (i : ι), MeasureTheory.AEStronglyMeasurable (g i) μ) : MeasureTheory.UnifIntegrable (f + g) p μ := by
  apply _root_.MeasureTheory.UnifIntegrable.add <;> assumption

theorem CompatibilityTheory.MeasureTheory.pdf.IsUniform.measure_preimage.{u_1, u_2} {E : Type u_1} [MeasurableSpace E] {μ : MeasureTheory.Measure E} {Ω : Type u_2} {x__ : MeasurableSpace Ω} {ℙ : MeasureTheory.Measure Ω} {X : Ω → E} {s : Set E} (hns : (μ : Set E → ENNReal) s ≠ (0 : ENNReal)) (hnt : (μ : Set E → ENNReal) s ≠ ⊤) (hu : MeasureTheory.pdf.IsUniform X s ℙ μ) {A : Set E} (hA : MeasurableSet A) : (ℙ : Set Ω → ENNReal) (X ⁻¹' A) = (μ : Set E → ENNReal) (s ∩ A) / (μ : Set E → ENNReal) s := by
  apply _root_.MeasureTheory.pdf.IsUniform.measure_preimage <;> assumption

theorem CompatibilityTheory.MeasureTheory.pdf.IsUniform.aemeasurable.{u_1, u_2} {E : Type u_1} [MeasurableSpace E] {μ : MeasureTheory.Measure E} {Ω : Type u_2} {x__ : MeasurableSpace Ω} {ℙ : MeasureTheory.Measure Ω} {X : Ω → E} {s : Set E} (hns : (μ : Set E → ENNReal) s ≠ (0 : ENNReal)) (hnt : (μ : Set E → ENNReal) s ≠ ⊤) (hu : MeasureTheory.pdf.IsUniform X s ℙ μ) : AEMeasurable X ℙ := by
  apply _root_.MeasureTheory.pdf.IsUniform.aemeasurable <;> assumption

theorem CompatibilityTheory.DirectSum.decompose_bracket.{u_1, u_3, u_4} {ι : Type u_1} {R : Type u_3} {L : Type u_4} [DecidableEq ι] [AddCommMonoid ι] [CommRing R] [LieRing L] [LieAlgebra R L] (ℒ : ι → Submodule R L) [GradedLieAlgebra ℒ] (x y : L) : (DirectSum.decompose ℒ : L → DirectSum ι fun (i : ι) => ↥(ℒ i)) ⁅x, y⁆ = ⁅(DirectSum.decompose ℒ : L → DirectSum ι fun (i : ι) => ↥(ℒ i)) x, (DirectSum.decompose ℒ : L → DirectSum ι fun (i : ι) => ↥(ℒ i)) y⁆ := by
  apply _root_.DirectSum.decompose_bracket

@[simp 1100] theorem CompatibilityTheory.MvPolynomial.coeff_add_single_C.{u, u_1} {R : Type u} {σ : Type u_1} [CommSemiring R] {n : ℕ} [NeZero n] {m : σ →₀ ℕ} (a : R) (i : σ) : MvPolynomial.coeff (m + fun₀ | i => n) ((MvPolynomial.C : R → MvPolynomial σ R) a) = (0 : R) := by
  apply _root_.MvPolynomial.coeff_add_single_C

@[simp 1100] theorem CompatibilityTheory.MvPolynomial.coeff_expand_smul.{u_1, u_3} {σ : Type u_1} {R : Type u_3} [CommSemiring R] (p : ℕ) (hp : p ≠ (0 : ℕ)) (φ : MvPolynomial σ R) (m : σ →₀ ℕ) : MvPolynomial.coeff (p • m) ((MvPolynomial.expand p : MvPolynomial σ R → MvPolynomial σ R) φ) = MvPolynomial.coeff m φ := by
  apply _root_.MvPolynomial.coeff_expand_smul; assumption

@[simp 1100] theorem CompatibilityTheory.MvPolynomial.coeff_modMonomial_of_not_le.{u_1, u_2} {σ : Type u_1} {R : Type u_2} [CommSemiring R] {s' s : σ →₀ ℕ} (x : MvPolynomial σ R) (h : ¬s ≤ s') : MvPolynomial.coeff s' (MvPolynomial.modMonomial x s) = MvPolynomial.coeff s' x := by
  apply _root_.MvPolynomial.coeff_modMonomial_of_not_le; assumption

@[simp 1100] theorem CompatibilityTheory.MvPolynomial.coeff_mul_monomial.{u, u_1} {R : Type u} {σ : Type u_1} [CommSemiring R] (m s : σ →₀ ℕ) (r : R) (p : MvPolynomial σ R) : MvPolynomial.coeff (m + s) (p * (MvPolynomial.monomial s : R → MvPolynomial σ R) r) = MvPolynomial.coeff m p * r := by
  apply _root_.MvPolynomial.coeff_mul_monomial

theorem CompatibilityTheory.MvPolynomial.coeff_one.{u, u_1} {R : Type u} {σ : Type u_1} [CommSemiring R] [DecidableEq σ] (m : σ →₀ ℕ) : MvPolynomial.coeff m (1 : MvPolynomial σ R) = if (0 : σ →₀ ℕ) = m then (1 : R) else (0 : R) := by
  apply _root_.MvPolynomial.coeff_one

@[simp 1100] theorem CompatibilityTheory.MvPolynomial.coeff_rename_mapDomain.{u_1, u_2, u_4} {σ : Type u_1} {τ : Type u_2} {R : Type u_4} [CommSemiring R] (f : σ → τ) (hf : Function.Injective f) (φ : MvPolynomial σ R) (d : σ →₀ ℕ) : MvPolynomial.coeff (Finsupp.mapDomain f d) ((MvPolynomial.rename f : MvPolynomial σ R → MvPolynomial τ R) φ) = MvPolynomial.coeff d φ := by
  apply _root_.MvPolynomial.coeff_rename_mapDomain; assumption

theorem CompatibilityTheory.MvPolynomial.coeff_weightedHomogeneousComponent.{u_1, u_2, u_3} {R : Type u_1} {M : Type u_2} [CommSemiring R] {σ : Type u_3} [AddCommMonoid M] {w : σ → M} (n : M) (φ : MvPolynomial σ R) [DecidableEq M] (d : σ →₀ ℕ) : MvPolynomial.coeff d ((MvPolynomial.weightedHomogeneousComponent w n : MvPolynomial σ R → MvPolynomial σ R) φ) = if (Finsupp.weight w : (σ →₀ ℕ) → M) d = n then MvPolynomial.coeff d φ else (0 : R) := by
  apply _root_.MvPolynomial.coeff_weightedHomogeneousComponent

theorem CompatibilityTheory.MvPolynomial.coeff_X_pow.{u, u_1} {R : Type u} {σ : Type u_1} [CommSemiring R] [DecidableEq σ] (i : σ) (m : σ →₀ ℕ) (k : ℕ) : MvPolynomial.coeff m (MvPolynomial.X i ^ k) = if (fun₀ | i => k) = m then (1 : R) else (0 : R) := by
  apply _root_.MvPolynomial.coeff_X_pow

@[simp 1100] theorem CompatibilityTheory.MvPolynomial.coeff_zero_X.{u, u_1} {R : Type u} {σ : Type u_1} [CommSemiring R] (i : σ) : MvPolynomial.coeff (0 : σ →₀ ℕ) (MvPolynomial.X i) = (0 : R) := by
  apply _root_.MvPolynomial.coeff_zero_X

theorem CompatibilityTheory.MvPolynomial.eq_C_of_isEmpty.{u, u_1} {R : Type u} {σ : Type u_1} [CommSemiring R] [IsEmpty σ] (p : MvPolynomial σ R) : p = (MvPolynomial.C : R → MvPolynomial σ R) (MvPolynomial.coeff (0 : σ →₀ ℕ) p) := by
  apply _root_.MvPolynomial.eq_C_of_isEmpty

theorem CompatibilityTheory.MvPolynomial.eval₂_eq'.{u, v, u_1} {R : Type u} {S₁ : Type v} {σ : Type u_1} [CommSemiring R] [CommSemiring S₁] [Fintype σ] (g : R →+* S₁) (X : σ → S₁) (f : MvPolynomial σ R) : MvPolynomial.eval₂ g X f = ∑ d ∈ MvPolynomial.support f, (g : R → S₁) (MvPolynomial.coeff d f) * ∏ i : σ, X i ^ (d : σ → ℕ) i := by
  apply _root_.MvPolynomial.eval₂_eq'

theorem CompatibilityTheory.MvPolynomial.homogeneousComponent_apply.{u_1, u_3} {σ : Type u_1} {R : Type u_3} [CommSemiring R] (n : ℕ) (φ : MvPolynomial σ R) : (MvPolynomial.homogeneousComponent n : MvPolynomial σ R → MvPolynomial σ R) φ = ∑ d ∈ MvPolynomial.support φ with (Finsupp.degree : (σ →₀ ℕ) → ℕ) d = n, (MvPolynomial.monomial d : R → MvPolynomial σ R) (MvPolynomial.coeff d φ) := by
  apply _root_.MvPolynomial.homogeneousComponent_apply

@[simp 1100] theorem CompatibilityTheory.MvPolynomial.mem_support_iff.{u, u_1} {R : Type u} {σ : Type u_1} [CommSemiring R] {p : MvPolynomial σ R} {m : σ →₀ ℕ} : m ∈ MvPolynomial.support p ↔ MvPolynomial.coeff m p ≠ (0 : R) := by
  apply _root_.MvPolynomial.mem_support_iff

@[simp 1100] theorem CompatibilityTheory.MvPolynomial.support_sum_monomial_coeff.{u, u_1} {R : Type u} {σ : Type u_1} [CommSemiring R] (p : MvPolynomial σ R) : ∑ v ∈ MvPolynomial.support p, (MvPolynomial.monomial v : R → MvPolynomial σ R) (MvPolynomial.coeff v p) = p := by
  apply _root_.MvPolynomial.support_sum_monomial_coeff

@[simp 1100] theorem CompatibilityTheory.FirstOrder.Ring.MvPolynomialSupportLEEquiv_symm_apply_coeff.{u_1, u_2, u_3} {ι : Type u_1} {κ : Type u_2} {R : Type u_3} [DecidableEq κ] [CommRing R] [DecidableEq R] (p : ι → MvPolynomial κ R) : ((Equiv.symm (FirstOrder.Ring.mvPolynomialSupportLEEquiv fun (i : ι) => MvPolynomial.support (p i)) : ((i : ι) × ↥(MvPolynomial.support (p i)) → R) → { p_1 : ι → MvPolynomial κ R // ∀ (i : ι), MvPolynomial.support (p_1 i) ⊆ MvPolynomial.support (p i) }) fun (i : (i : ι) × ↥(MvPolynomial.support (p i))) => MvPolynomial.coeff (↑(Sigma.snd i) : κ →₀ ℕ) (p (Sigma.fst i))) = (⟨p, fun (x : ι) => Finset.Subset.refl (MvPolynomial.support (p x))⟩ : { p_1 : ι → MvPolynomial κ R // ∀ (i : ι), MvPolynomial.support (p_1 i) ⊆ MvPolynomial.support (p i) }) := by
  apply _root_.FirstOrder.Ring.MvPolynomialSupportLEEquiv_symm_apply_coeff

theorem CompatibilityTheory.MvPolynomial.as_sum.{u, u_1} {R : Type u} {σ : Type u_1} [CommSemiring R] (p : MvPolynomial σ R) : p = ∑ v ∈ MvPolynomial.support p, (MvPolynomial.monomial v : R → MvPolynomial σ R) (MvPolynomial.coeff v p) := by
  apply _root_.MvPolynomial.as_sum

@[simp 1100] theorem CompatibilityTheory.MvPolynomial.coeff_add.{u, u_1} {R : Type u} {σ : Type u_1} [CommSemiring R] (m : σ →₀ ℕ) (p q : MvPolynomial σ R) : MvPolynomial.coeff m (p + q) = MvPolynomial.coeff m p + MvPolynomial.coeff m q := by
  apply _root_.MvPolynomial.coeff_add

@[simp 1100] theorem CompatibilityTheory.MvPolynomial.coeff_C.{u, u_1} {R : Type u} {σ : Type u_1} [CommSemiring R] [DecidableEq σ] (m : σ →₀ ℕ) (a : R) : MvPolynomial.coeff m ((MvPolynomial.C : R → MvPolynomial σ R) a) = if (0 : σ →₀ ℕ) = m then a else (0 : R) := by
  apply _root_.MvPolynomial.coeff_C

@[simp 1100] theorem CompatibilityTheory.MvPolynomial.coeff_divMonomial.{u_1, u_2} {σ : Type u_1} {R : Type u_2} [CommSemiring R] (s : σ →₀ ℕ) (x : MvPolynomial σ R) (s' : σ →₀ ℕ) : MvPolynomial.coeff s' (MvPolynomial.divMonomial x s) = MvPolynomial.coeff (s + s') x := by
  apply _root_.MvPolynomial.coeff_divMonomial

@[simp 1100] theorem CompatibilityTheory.MvPolynomial.coeff_expand_zero.{u_1, u_3} {σ : Type u_1} {R : Type u_3} [CommSemiring R] (p : ℕ) (hp : p ≠ (0 : ℕ)) (φ : MvPolynomial σ R) : MvPolynomial.coeff (0 : σ →₀ ℕ) ((MvPolynomial.expand p : MvPolynomial σ R → MvPolynomial σ R) φ) = MvPolynomial.coeff (0 : σ →₀ ℕ) φ := by
  apply _root_.MvPolynomial.coeff_expand_zero; assumption

theorem CompatibilityTheory.MvPolynomial.coeff_map.{u, v, u_1} {R : Type u} {S₁ : Type v} {σ : Type u_1} [CommSemiring R] [CommSemiring S₁] (f : R →+* S₁) (p : MvPolynomial σ R) (m : σ →₀ ℕ) : MvPolynomial.coeff m ((MvPolynomial.map f : MvPolynomial σ R → MvPolynomial σ S₁) p) = (f : R → S₁) (MvPolynomial.coeff m p) := by
  apply _root_.MvPolynomial.coeff_map

@[simp 1100] theorem CompatibilityTheory.MvPolynomial.coeff_monomial.{u, u_1} {R : Type u} {σ : Type u_1} [CommSemiring R] [DecidableEq σ] (m n : σ →₀ ℕ) (a : R) : MvPolynomial.coeff m ((MvPolynomial.monomial n : R → MvPolynomial σ R) a) = if n = m then a else (0 : R) := by
  apply _root_.MvPolynomial.coeff_monomial

theorem CompatibilityTheory.MvPolynomial.coeff_mul_monomial'.{u, u_1} {R : Type u} {σ : Type u_1} [CommSemiring R] (m s : σ →₀ ℕ) (r : R) (p : MvPolynomial σ R) : MvPolynomial.coeff m (p * (MvPolynomial.monomial s : R → MvPolynomial σ R) r) = if s ≤ m then MvPolynomial.coeff (m - s) p * r else (0 : R) := by
  apply _root_.MvPolynomial.coeff_mul_monomial'

theorem CompatibilityTheory.MvPolynomial.coeff_pderiv.{u, v} {R : Type u} {σ : Type v} [CommSemiring R] {i : σ} (p : MvPolynomial σ R) (m : σ →₀ ℕ) : MvPolynomial.coeff m ((MvPolynomial.pderiv i : MvPolynomial σ R → MvPolynomial σ R) p) = MvPolynomial.coeff (m + fun₀ | i => (1 : ℕ)) p * ((↑((m : σ → ℕ) i) : R) + (1 : R)) := by
  apply _root_.MvPolynomial.coeff_pderiv

@[simp 1100] theorem CompatibilityTheory.MvPolynomial.coeff_smul.{u, u_1, u_2} {R : Type u} {σ : Type u_1} [CommSemiring R] {S₁ : Type u_2} [SMulZeroClass S₁ R] (m : σ →₀ ℕ) (C : S₁) (p : MvPolynomial σ R) : MvPolynomial.coeff m (C • p) = C • MvPolynomial.coeff m p := by
  apply _root_.MvPolynomial.coeff_smul

theorem CompatibilityTheory.MvPolynomial.coeff_X.{u, u_1} {R : Type u} {σ : Type u_1} [CommSemiring R] [DecidableEq σ] (i : σ) (m : σ →₀ ℕ) : MvPolynomial.coeff m (MvPolynomial.X i) = if (fun₀ | i => (1 : ℕ)) = m then (1 : R) else (0 : R) := by
  apply _root_.MvPolynomial.coeff_X

@[simp 1100] theorem CompatibilityTheory.MvPolynomial.coeff_X_same.{u, u_1} {R : Type u} {σ : Type u_1} [CommSemiring R] (i : σ) : MvPolynomial.coeff (fun₀ | i => (1 : ℕ)) (MvPolynomial.X i) = (1 : R) := by
  apply _root_.MvPolynomial.coeff_X_same

@[simp 1100] theorem CompatibilityTheory.MvPolynomial.homogeneousComponent_zero.{u_1, u_3} {σ : Type u_1} {R : Type u_3} [CommSemiring R] (φ : MvPolynomial σ R) : (MvPolynomial.homogeneousComponent (0 : ℕ) : MvPolynomial σ R → MvPolynomial σ R) φ = (MvPolynomial.C : R → MvPolynomial σ R) (MvPolynomial.coeff (0 : σ →₀ ℕ) φ) := by
  apply _root_.MvPolynomial.homogeneousComponent_zero

@[simp 1100] theorem CompatibilityTheory.MvPolynomial.lcoeff_apply.{u, u_1} (R : Type u) {σ : Type u_1} [CommSemiring R] (m : σ →₀ ℕ) (p : MvPolynomial σ R) : (MvPolynomial.lcoeff R m : MvPolynomial σ R → R) p = MvPolynomial.coeff m p := by
  apply _root_.MvPolynomial.lcoeff_apply

theorem CompatibilityTheory.MvPolynomial.mem_map_C_iff.{u, v} {R : Type u} {σ : Type v} [CommRing R] {I : Ideal R} {f : MvPolynomial σ R} : f ∈ Ideal.map MvPolynomial.C I ↔ ∀ (m : σ →₀ ℕ), MvPolynomial.coeff m f ∈ I := by
  apply _root_.MvPolynomial.mem_map_C_iff

theorem CompatibilityTheory.MvPolynomial.ne_zero_iff.{u, u_1} {R : Type u} {σ : Type u_1} [CommSemiring R] {p : MvPolynomial σ R} : p ≠ (0 : MvPolynomial σ R) ↔ ∃ (d : σ →₀ ℕ), MvPolynomial.coeff d p ≠ (0 : R) := by
  apply _root_.MvPolynomial.ne_zero_iff

theorem CompatibilityTheory.PowerSeries.derivative_inv'.{u_1} {R : Type u_1} [Field R] (f : PowerSeries R) : (PowerSeries.derivative R : PowerSeries R → PowerSeries R) f⁻¹ = -f⁻¹ ^ (2 : ℕ) * (PowerSeries.derivative R : PowerSeries R → PowerSeries R) f := by
  apply _root_.PowerSeries.derivative_inv'

theorem CompatibilityTheory.MvPolynomial.C_dvd_iff_dvd_coeff.{u, u_1} {R : Type u} {σ : Type u_1} [CommSemiring R] (r : R) (φ : MvPolynomial σ R) : (MvPolynomial.C : R → MvPolynomial σ R) r ∣ φ ↔ ∀ (i : σ →₀ ℕ), r ∣ MvPolynomial.coeff i φ := by
  apply _root_.MvPolynomial.C_dvd_iff_dvd_coeff

@[simp 1100] theorem CompatibilityTheory.MvPolynomial.coeff_addMonoidAlgebraMap.{u, v, u_1} {R : Type u} {S₁ : Type v} {σ : Type u_1} [CommSemiring R] [CommSemiring S₁] (g : S₁ →+ R) (φ : MvPolynomial σ S₁) (m : σ →₀ ℕ) : MvPolynomial.coeff m (AddMonoidAlgebra.map g φ) = (g : S₁ → R) (MvPolynomial.coeff m φ) := by
  apply _root_.MvPolynomial.coeff_addMonoidAlgebraMap

@[simp 1100] theorem CompatibilityTheory.MvPolynomial.coeff_C_mul.{u, u_1} {R : Type u} {σ : Type u_1} [CommSemiring R] (m : σ →₀ ℕ) (a : R) (p : MvPolynomial σ R) : MvPolynomial.coeff m ((MvPolynomial.C : R → MvPolynomial σ R) a * p) = a * MvPolynomial.coeff m p := by
  apply _root_.MvPolynomial.coeff_C_mul

theorem CompatibilityTheory.MvPolynomial.coeff_eq_zero_of_totalDegree_lt.{u, u_1} {R : Type u} {σ : Type u_1} [CommSemiring R] {f : MvPolynomial σ R} {d : σ →₀ ℕ} (h : MvPolynomial.totalDegree f < ∑ i ∈ Finsupp.support d, (d : σ → ℕ) i) : MvPolynomial.coeff d f = (0 : R) := by
  apply _root_.MvPolynomial.coeff_eq_zero_of_totalDegree_lt; assumption

theorem CompatibilityTheory.MvPolynomial.coeff_homogeneousComponent.{u_1, u_3} {σ : Type u_1} {R : Type u_3} [CommSemiring R] (n : ℕ) (φ : MvPolynomial σ R) (d : σ →₀ ℕ) : MvPolynomial.coeff d ((MvPolynomial.homogeneousComponent n : MvPolynomial σ R → MvPolynomial σ R) φ) = if (Finsupp.degree : (σ →₀ ℕ) → ℕ) d = n then MvPolynomial.coeff d φ else (0 : R) := by
  apply _root_.MvPolynomial.coeff_homogeneousComponent

@[simp 1100] theorem CompatibilityTheory.MvPolynomial.coeff_monomial_mul.{u, u_1} {R : Type u} {σ : Type u_1} [CommSemiring R] (m s : σ →₀ ℕ) (r : R) (p : MvPolynomial σ R) : MvPolynomial.coeff (s + m) ((MvPolynomial.monomial s : R → MvPolynomial σ R) r * p) = r * MvPolynomial.coeff m p := by
  apply _root_.MvPolynomial.coeff_monomial_mul

@[simp 1100] theorem CompatibilityTheory.MvPolynomial.coeff_mul_X.{u, u_1} {R : Type u} {σ : Type u_1} [CommSemiring R] (m : σ →₀ ℕ) (s : σ) (p : MvPolynomial σ R) : MvPolynomial.coeff (m + fun₀ | s => (1 : ℕ)) (p * MvPolynomial.X s) = MvPolynomial.coeff m p := by
  apply _root_.MvPolynomial.coeff_mul_X

@[simp 1100] theorem CompatibilityTheory.MvPolynomial.coeff_sub.{u, u_1} {R : Type u} (σ : Type u_1) [CommRing R] (m : σ →₀ ℕ) (p q : MvPolynomial σ R) : MvPolynomial.coeff m (p - q) = MvPolynomial.coeff m p - MvPolynomial.coeff m q := by
  apply _root_.MvPolynomial.coeff_sub

theorem CompatibilityTheory.MvPolynomial.coeff_X'.{u, u_1} {R : Type u} {σ : Type u_1} [CommSemiring R] [DecidableEq σ] (i : σ) (m : σ →₀ ℕ) : MvPolynomial.coeff m (MvPolynomial.X i) = if (fun₀ | i => (1 : ℕ)) = m then (1 : R) else (0 : R) := by
  apply _root_.MvPolynomial.coeff_X'

theorem CompatibilityTheory.MvPolynomial.eq_zero_iff.{u, u_1} {R : Type u} {σ : Type u_1} [CommSemiring R] {p : MvPolynomial σ R} : p = (0 : MvPolynomial σ R) ↔ ∀ (d : σ →₀ ℕ), MvPolynomial.coeff d p = (0 : R) := by
  apply _root_.MvPolynomial.eq_zero_iff

theorem CompatibilityTheory.MvPolynomial.ext.{u, u_1} {R : Type u} {σ : Type u_1} [CommSemiring R] (p q : MvPolynomial σ R) : (∀ (m : σ →₀ ℕ), MvPolynomial.coeff m p = MvPolynomial.coeff m q) → p = q := by
  apply _root_.MvPolynomial.ext

theorem CompatibilityTheory.MvPolynomial.IsHomogeneous.coeff_eq_zero.{u_1, u_3} {σ : Type u_1} {R : Type u_3} [CommSemiring R] {φ : MvPolynomial σ R} {n : ℕ} (hφ : MvPolynomial.IsHomogeneous φ n) {d : σ →₀ ℕ} (hd : (Finsupp.degree : (σ →₀ ℕ) → ℕ) d ≠ n) : MvPolynomial.coeff d φ = (0 : R) := by
  apply _root_.MvPolynomial.IsHomogeneous.coeff_eq_zero <;> assumption

theorem CompatibilityTheory.MvPolynomial.isUnit_iff.{u_1, u_2} {σ : Type u_1} {R : Type u_2} [CommRing R] {P : MvPolynomial σ R} : IsUnit P ↔ IsUnit (MvPolynomial.coeff (0 : σ →₀ ℕ) P) ∧ ∀ (i : σ →₀ ℕ), i ≠ (0 : σ →₀ ℕ) → IsNilpotent (MvPolynomial.coeff i P) := by
  apply _root_.MvPolynomial.isUnit_iff

theorem CompatibilityTheory.MvPolynomial.mem_pow_idealOfVars_iff'.{u_1, u_2} {σ : Type u_1} {R : Type u_2} [CommSemiring R] (n : ℕ) (p : MvPolynomial σ R) : p ∈ MvPolynomial.idealOfVars σ R ^ n ↔ ∀ (x : σ →₀ ℕ), (Finsupp.degree : (σ →₀ ℕ) → ℕ) x < n → MvPolynomial.coeff x p = (0 : R) := by
  apply _root_.MvPolynomial.mem_pow_idealOfVars_iff'

theorem CompatibilityTheory.MvPolynomial.notMem_support_iff.{u, u_1} {R : Type u} {σ : Type u_1} [CommSemiring R] {p : MvPolynomial σ R} {m : σ →₀ ℕ} : m ∉ MvPolynomial.support p ↔ MvPolynomial.coeff m p = (0 : R) := by
  apply _root_.MvPolynomial.notMem_support_iff

@[simp 1100] theorem CompatibilityTheory.MvPolynomial.weightedHomogeneousComponent_zero.{u_1, u_2, u_3} {R : Type u_1} {M : Type u_2} [CommSemiring R] {σ : Type u_3} [AddCommMonoid M] [PartialOrder M] {w : σ → M} (φ : MvPolynomial σ R) [CanonicallyOrderedAdd M] [IsAddTorsionFree M] (hw : ∀ (i : σ), w i ≠ (0 : M)) : (MvPolynomial.weightedHomogeneousComponent w (0 : M) : MvPolynomial σ R → MvPolynomial σ R) φ = (MvPolynomial.C : R → MvPolynomial σ R) (MvPolynomial.coeff (0 : σ →₀ ℕ) φ) := by
  apply _root_.MvPolynomial.weightedHomogeneousComponent_zero; assumption

theorem CompatibilityTheory.MvPowerSeries.coeff_trunc'.{u_1, u_2} {σ : Type u_1} {R : Type u_2} [DecidableEq σ] [CommSemiring R] (m n : σ →₀ ℕ) (φ : MvPowerSeries σ R) : MvPolynomial.coeff m ((MvPowerSeries.trunc' R n : MvPowerSeries σ R → MvPolynomial σ R) φ) = if m ≤ n then (MvPowerSeries.coeff m : MvPowerSeries σ R → R) φ else (0 : R) := by
  apply _root_.MvPowerSeries.coeff_trunc'

theorem CompatibilityTheory.MvPowerSeries.coeff_truncTotal.{u_1, u_2} {σ : Type u_1} {R : Type u_2} {n : ℕ} [Finite σ] [CommSemiring R] (p : MvPowerSeries σ R) {x : σ →₀ ℕ} (h : (Finsupp.degree : (σ →₀ ℕ) → ℕ) x < n) : MvPolynomial.coeff x ((MvPowerSeries.truncTotal n : MvPowerSeries σ R → MvPolynomial σ R) p) = (MvPowerSeries.coeff x : MvPowerSeries σ R → R) p := by
  apply _root_.MvPowerSeries.coeff_truncTotal; assumption

theorem CompatibilityTheory.PowerSeries.deriv_log.{u_1} {A : Type u_1} [CommRing A] [Algebra ℚ A] : (PowerSeries.derivative A : PowerSeries A → PowerSeries A) (PowerSeries.log A) = PowerSeries.mk fun (n : ℕ) => (Algebra.algebraMap ℚ A : ℚ → A) ((-1 : ℚ) ^ n) := by
  simpa using _root_.PowerSeries.deriv_log ..

@[simp 1100] theorem CompatibilityTheory.MvPolynomial.coe_coeffsIn.{u_2, u_3, u_4} {R : Type u_2} {S : Type u_3} (σ : Type u_4) [CommSemiring R] [CommSemiring S] [Module R S] (M : Submodule R S) : (↑(MvPolynomial.coeffsIn σ M) : Set (MvPolynomial σ S)) = {p : MvPolynomial σ S | ∀ (i : σ →₀ ℕ), MvPolynomial.coeff i p ∈ M} := by
  apply _root_.MvPolynomial.coe_coeffsIn

@[simp 1100] theorem CompatibilityTheory.MvPolynomial.coeffAddMonoidHom_apply.{u, u_1} {R : Type u} {σ : Type u_1} [CommSemiring R] (m : σ →₀ ℕ) (p : MvPolynomial σ R) : (MvPolynomial.coeffAddMonoidHom m : MvPolynomial σ R → R) p = MvPolynomial.coeff m p := by
  apply _root_.MvPolynomial.coeffAddMonoidHom_apply

@[simp 1100] theorem CompatibilityTheory.MvPolynomial.coeff_coe.{u_1, u_2} {σ : Type u_1} {R : Type u_2} [CommSemiring R] (φ : MvPolynomial σ R) (n : σ →₀ ℕ) : (MvPowerSeries.coeff n : MvPowerSeries σ R → R) (↑φ : MvPowerSeries σ R) = MvPolynomial.coeff n φ := by
  apply _root_.MvPolynomial.coeff_coe

theorem CompatibilityTheory.MvPolynomial.coeff_mem_coeffs.{u, u_1} {R : Type u} {σ : Type u_1} [CommSemiring R] {p : MvPolynomial σ R} (m : σ →₀ ℕ) (h : MvPolynomial.coeff m p ≠ (0 : R)) : MvPolynomial.coeff m p ∈ MvPolynomial.coeffs p := by
  apply _root_.MvPolynomial.coeff_mem_coeffs; assumption

theorem CompatibilityTheory.MvPolynomial.coeff_monomial_mul'.{u, u_1} {R : Type u} {σ : Type u_1} [CommSemiring R] (m s : σ →₀ ℕ) (r : R) (p : MvPolynomial σ R) : MvPolynomial.coeff m ((MvPolynomial.monomial s : R → MvPolynomial σ R) r * p) = if s ≤ m then r * MvPolynomial.coeff (m - s) p else (0 : R) := by
  apply _root_.MvPolynomial.coeff_monomial_mul'

theorem CompatibilityTheory.MvPolynomial.coeff_mul_X'.{u, u_1} {R : Type u} {σ : Type u_1} [CommSemiring R] [DecidableEq σ] (m : σ →₀ ℕ) (s : σ) (p : MvPolynomial σ R) : MvPolynomial.coeff m (p * MvPolynomial.X s) = if s ∈ Finsupp.support m then MvPolynomial.coeff (m - fun₀ | s => (1 : ℕ)) p else (0 : R) := by
  apply _root_.MvPolynomial.coeff_mul_X'

@[simp 1100] theorem CompatibilityTheory.MvPolynomial.coeff_rename_embDomain.{u_1, u_2, u_4} {σ : Type u_1} {τ : Type u_2} {R : Type u_4} [CommSemiring R] (f : σ ↪ τ) (φ : MvPolynomial σ R) (d : σ →₀ ℕ) : MvPolynomial.coeff (Finsupp.embDomain f d) ((MvPolynomial.rename (⇑f : σ → τ) : MvPolynomial σ R → MvPolynomial τ R) φ) = MvPolynomial.coeff d φ := by
  apply _root_.MvPolynomial.coeff_rename_embDomain

@[simp 1100] theorem CompatibilityTheory.MvPolynomial.coeff_rTensorAlgEquiv_tmul.{u, v, u_1, u_3} {R : Type u} {N : Type v} [CommSemiring R] {σ : Type u_1} {S : Type u_3} [CommSemiring S] [Algebra R S] [CommSemiring N] [Algebra R N] (s : S) (p : MvPolynomial σ N) (d : σ →₀ ℕ) : MvPolynomial.coeff d ((MvPolynomial.rTensorAlgEquiv : TensorProduct R S (MvPolynomial σ N) → MvPolynomial σ (TensorProduct R S N)) (s ⊗ₜ[R] p)) = s ⊗ₜ[R] MvPolynomial.coeff d p := by
  apply _root_.MvPolynomial.coeff_rTensorAlgEquiv_tmul

theorem CompatibilityTheory.MvPolynomial.coeff_sum.{u, u_1, u_2} {R : Type u} {σ : Type u_1} [CommSemiring R] {X : Type u_2} (s : Finset X) (f : X → MvPolynomial σ R) (m : σ →₀ ℕ) : MvPolynomial.coeff m (∑ x ∈ s, f x) = ∑ x ∈ s, MvPolynomial.coeff m (f x) := by
  apply _root_.MvPolynomial.coeff_sum

theorem CompatibilityTheory.MvPolynomial.coeff_uniqueAlgEquiv.{u, u_1} (R : Type u) {σ : Type u_1} [CommSemiring R] [Unique σ] (P : MvPolynomial σ R) (n : ℕ) : Polynomial.coeff ((MvPolynomial.uniqueAlgEquiv R σ : MvPolynomial σ R → Polynomial R) P) n = MvPolynomial.coeff (fun₀ | Inhabited.default => n) P := by
  apply _root_.MvPolynomial.coeff_uniqueAlgEquiv

@[simp 1100] theorem CompatibilityTheory.MvPolynomial.coeff_X_mul.{u, u_1} {R : Type u} {σ : Type u_1} [CommSemiring R] (m : σ →₀ ℕ) (s : σ) (p : MvPolynomial σ R) : MvPolynomial.coeff ((fun₀ | s => (1 : ℕ)) + m) (MvPolynomial.X s * p) = MvPolynomial.coeff m p := by
  apply _root_.MvPolynomial.coeff_X_mul

@[simp 1100] theorem CompatibilityTheory.MvPolynomial.coeff_zero_C.{u, u_1} {R : Type u} {σ : Type u_1} [CommSemiring R] (a : R) : MvPolynomial.coeff (0 : σ →₀ ℕ) ((MvPolynomial.C : R → MvPolynomial σ R) a) = a := by
  apply _root_.MvPolynomial.coeff_zero_C

theorem CompatibilityTheory.MvPolynomial.eval_eq.{u, u_1} {R : Type u} {σ : Type u_1} [CommSemiring R] (X : σ → R) (f : MvPolynomial σ R) : (MvPolynomial.eval X : MvPolynomial σ R → R) f = ∑ d ∈ MvPolynomial.support f, MvPolynomial.coeff d f * ∏ i ∈ Finsupp.support d, X i ^ (d : σ → ℕ) i := by
  apply _root_.MvPolynomial.eval_eq

protected theorem CompatibilityTheory.MvPolynomial.ext_iff.{u, u_1} {R : Type u} {σ : Type u_1} [CommSemiring R] {p q : MvPolynomial σ R} : p = q ↔ ∀ (m : σ →₀ ℕ), MvPolynomial.coeff m p = MvPolynomial.coeff m q := by
  apply _root_.MvPolynomial.ext_iff

theorem CompatibilityTheory.MvPolynomial.sum_def.{u, u_1, u_2} {R : Type u} {σ : Type u_1} [CommSemiring R] {A : Type u_2} [AddCommMonoid A] {p : MvPolynomial σ R} {b : (σ →₀ ℕ) → R → A} : Finsupp.sum (AddMonoidAlgebra.coeff p) b = ∑ m ∈ MvPolynomial.support p, b m (MvPolynomial.coeff m p) := by
  apply _root_.MvPolynomial.sum_def

theorem CompatibilityTheory.MvPowerSeries.coeff_truncTotal_eq_ite.{u_1, u_2} {σ : Type u_1} {R : Type u_2} {n : ℕ} [Finite σ] [CommSemiring R] (p : MvPowerSeries σ R) {x : σ →₀ ℕ} : MvPolynomial.coeff x ((MvPowerSeries.truncTotal n : MvPowerSeries σ R → MvPolynomial σ R) p) = if (Finsupp.degree : (σ →₀ ℕ) → ℕ) x < n then (MvPowerSeries.coeff x : MvPowerSeries σ R → R) p else (0 : R) := by
  apply _root_.MvPowerSeries.coeff_truncTotal_eq_ite

theorem CompatibilityTheory.MvPolynomial.coeff_expand_of_not_dvd.{u_1, u_3} {σ : Type u_1} {R : Type u_3} [CommSemiring R] {p : ℕ} (φ : MvPolynomial σ R) {m : σ →₀ ℕ} {i : σ} (h : ¬p ∣ (m : σ → ℕ) i) : MvPolynomial.coeff m ((MvPolynomial.expand p : MvPolynomial σ R → MvPolynomial σ R) φ) = (0 : R) := by
  apply _root_.MvPolynomial.coeff_expand_of_not_dvd <;> assumption

@[simp 1100] theorem CompatibilityTheory.MvPolynomial.coeff_modMonomial_of_le.{u_1, u_2} {σ : Type u_1} {R : Type u_2} [CommSemiring R] {s' s : σ →₀ ℕ} (x : MvPolynomial σ R) (h : s ≤ s') : MvPolynomial.coeff s' (MvPolynomial.modMonomial x s) = (0 : R) := by
  apply _root_.MvPolynomial.coeff_modMonomial_of_le; assumption

theorem CompatibilityTheory.MvPolynomial.coeff_mul.{u, u_1} {R : Type u} {σ : Type u_1} [CommSemiring R] [DecidableEq σ] (p q : MvPolynomial σ R) (n : σ →₀ ℕ) : MvPolynomial.coeff n (p * q) = ∑ x ∈ Finset.HasAntidiagonal.antidiagonal n, MvPolynomial.coeff (Prod.fst x) p * MvPolynomial.coeff (Prod.snd x) q := by
  apply _root_.MvPolynomial.coeff_mul

@[simp 1100] theorem CompatibilityTheory.MvPolynomial.coeff_neg.{u, u_1} {R : Type u} (σ : Type u_1) [CommRing R] (m : σ →₀ ℕ) (p : MvPolynomial σ R) : MvPolynomial.coeff m (-p) = -MvPolynomial.coeff m p := by
  apply _root_.MvPolynomial.coeff_neg

theorem CompatibilityTheory.MvPolynomial.coeff_rename_eq_zero.{u_1, u_2, u_4} {σ : Type u_1} {τ : Type u_2} {R : Type u_4} [CommSemiring R] (f : σ → τ) (φ : MvPolynomial σ R) (d : τ →₀ ℕ) (h : ∀ (u : σ →₀ ℕ), Finsupp.mapDomain f u = d → MvPolynomial.coeff u φ = (0 : R)) : MvPolynomial.coeff d ((MvPolynomial.rename f : MvPolynomial σ R → MvPolynomial τ R) φ) = (0 : R) := by
  apply _root_.MvPolynomial.coeff_rename_eq_zero; assumption

@[simp 1100] theorem CompatibilityTheory.MvPolynomial.coeff_single_X.{u, u_1} {R : Type u} {σ : Type u_1} [CommSemiring R] [DecidableEq σ] (s s' : σ) (n : ℕ) : MvPolynomial.coeff (fun₀ | s' => n) (MvPolynomial.X s) = if n = (1 : ℕ) ∧ s = s' then (1 : R) else (0 : R) := by
  apply _root_.MvPolynomial.coeff_single_X

theorem CompatibilityTheory.MvPolynomial.coeff_X_mul'.{u, u_1} {R : Type u} {σ : Type u_1} [CommSemiring R] [DecidableEq σ] (m : σ →₀ ℕ) (s : σ) (p : MvPolynomial σ R) : MvPolynomial.coeff m (MvPolynomial.X s * p) = if s ∈ Finsupp.support m then MvPolynomial.coeff (m - fun₀ | s => (1 : ℕ)) p else (0 : R) := by
  apply _root_.MvPolynomial.coeff_X_mul'

@[simp 1100] theorem CompatibilityTheory.MvPolynomial.coeff_zero_one.{u, u_1} {R : Type u} {σ : Type u_1} [CommSemiring R] : MvPolynomial.coeff (0 : σ →₀ ℕ) (1 : MvPolynomial σ R) = (1 : R) := by
  apply _root_.MvPolynomial.coeff_zero_one

theorem CompatibilityTheory.MvPolynomial.eval₂_eq.{u, v, u_1} {R : Type u} {S₁ : Type v} {σ : Type u_1} [CommSemiring R] [CommSemiring S₁] (g : R →+* S₁) (X : σ → S₁) (f : MvPolynomial σ R) : MvPolynomial.eval₂ g X f = ∑ d ∈ MvPolynomial.support f, (g : R → S₁) (MvPolynomial.coeff d f) * ∏ i ∈ Finsupp.support d, X i ^ (d : σ → ℕ) i := by
  apply _root_.MvPolynomial.eval₂_eq

theorem CompatibilityTheory.MvPolynomial.eval_eq'.{u, u_1} {R : Type u} {σ : Type u_1} [CommSemiring R] [Fintype σ] (X : σ → R) (f : MvPolynomial σ R) : (MvPolynomial.eval X : MvPolynomial σ R → R) f = ∑ d ∈ MvPolynomial.support f, MvPolynomial.coeff d f * ∏ i : σ, X i ^ (d : σ → ℕ) i := by
  apply _root_.MvPolynomial.eval_eq'

theorem CompatibilityTheory.MvPolynomial.finSuccEquiv_coeff_coeff.{u} {R : Type u} [CommSemiring R] {n : ℕ} (m : Fin n →₀ ℕ) (f : MvPolynomial (Fin (n + (1 : ℕ))) R) (i : ℕ) : MvPolynomial.coeff m (Polynomial.coeff ((MvPolynomial.finSuccEquiv R n : MvPolynomial (Fin (n + (1 : ℕ))) R → Polynomial (MvPolynomial (Fin n) R)) f) i) = MvPolynomial.coeff (Finsupp.cons i m) f := by
  apply _root_.MvPolynomial.finSuccEquiv_coeff_coeff

theorem CompatibilityTheory.MvPolynomial.mem_coeffs_iff.{u, u_1} {R : Type u} {σ : Type u_1} [CommSemiring R] {p : MvPolynomial σ R} {c : R} : c ∈ MvPolynomial.coeffs p ↔ ∃ n ∈ MvPolynomial.support p, c = MvPolynomial.coeff n p := by
  apply _root_.MvPolynomial.mem_coeffs_iff

theorem CompatibilityTheory.MvPolynomial.optionEquivLeft_coeff_coeff.{u, u_1} (R : Type u) {σ : Type u_1} [CommSemiring R] (p : MvPolynomial (Option σ) R) (m : ℕ) (d : σ →₀ ℕ) : MvPolynomial.coeff d (Polynomial.coeff ((MvPolynomial.optionEquivLeft R σ : MvPolynomial (Option σ) R → Polynomial (MvPolynomial σ R)) p) m) = MvPolynomial.coeff (Finsupp.optionElim m d) p := by
  apply _root_.MvPolynomial.optionEquivLeft_coeff_coeff

theorem CompatibilityTheory.MvPolynomial.totalDegree_eq_zero_iff_eq_C.{u, u_1} {R : Type u} {σ : Type u_1} [CommSemiring R] {p : MvPolynomial σ R} : MvPolynomial.totalDegree p = (0 : ℕ) ↔ p = (MvPolynomial.C : R → MvPolynomial σ R) (MvPolynomial.coeff (0 : σ →₀ ℕ) p) := by
  apply _root_.MvPolynomial.totalDegree_eq_zero_iff_eq_C

theorem CompatibilityTheory.MvPowerSeries.coeff_truncTotal_eq_zero.{u_1, u_2} {σ : Type u_1} {R : Type u_2} {n : ℕ} [Finite σ] [CommSemiring R] (p : MvPowerSeries σ R) {x : σ →₀ ℕ} (h : n ≤ (Finsupp.degree : (σ →₀ ℕ) → ℕ) x) : MvPolynomial.coeff x ((MvPowerSeries.truncTotal n : MvPowerSeries σ R → MvPolynomial σ R) p) = (0 : R) := by
  apply _root_.MvPowerSeries.coeff_truncTotal_eq_zero; assumption

end

@[expose, reducible] def CompatibilityTheory.Polynomial.coeff {R : Type*} [Semiring R] :
    Polynomial R → ℕ → R :=
  fun p => ⇑(_root_.Polynomial.coeff p)

end
