import Reciprocity.FontaineMazur.DeRham.Kummer.Cover.UnionOfCovers
import ForMathlib.Compatibility.MemLp

noncomputable section

open Polynomial PeriodRingTheory

namespace FontaineMazurTheory.DeRham.Kummer

theorem isCoprime_X_of_isCoprime {R S : Type} [CommRing R] [IsLocalRing R] [CommRing S] [Algebra R[X] S]
    [Algebra.IsIntegral R[X] S] {d : R} (nonunit : ¬IsUnit d) {e : S}
    (h : IsCoprime e (algebraMap R[X] S (C d))) : IsCoprime e (algebraMap R[X] S X) := by
  rw [← Ideal.isCoprime_span_singleton_iff, Ideal.isCoprime_iff_sup_eq]
  by_contra ne
  obtain ⟨M, max, le⟩ := Ideal.exists_le_maximal _ ne
  simp only [sup_le_iff, Ideal.span_singleton_le_iff_mem] at le
  have below := CompatibilityTheory.Ideal.isMaximal_comap_of_isIntegral_of_isMaximal (R := R[X]) M
  obtain ⟨y, P, mem, one⟩ := below.exists_inv (x := C d) fun mem => by
    obtain ⟨a, b, one⟩ := h
    exact max.ne_top (M.eq_top_iff_one.2 (one ▸ add_mem (M.mul_mem_left _ le.1) (M.mul_mem_left _ mem)))
  have unit : IsUnit (P.coeff 0) :=
    (IsLocalRing.isUnit_or_isUnit_of_add_one (a := y.coeff 0 * d)
      (by simpa using congrArg (coeff · 0) one)).resolve_left fun h => nonunit (isUnit_of_mul_isUnit_right h)
  rw [← divX_mul_X_add P, Ideal.add_mem_iff_right _ (Ideal.mul_mem_left _ _ (Ideal.mem_comap.2 le.2))] at mem
  exact below.ne_top (Ideal.eq_top_of_isUnit_mem _ mem (unit.map C))

structure Cover (R : Type) [CommRing R] where
  B : Type
  [commRing : CommRing B]
  [algebra : Algebra R B]
  [algebraX : Algebra R[X] B]
  [isScalarTower : IsScalarTower R R[X] B]
  [isDomain : IsDomain B]
  [finite : Module.Finite R[X] B]
  [faithful : FaithfulSMul R[X] B]

namespace Cover

attribute [instance] commRing algebra algebraX isScalarTower isDomain finite faithful

variable {R : Type} [CommRing R]

def x (Y : Cover R) : Y.B := algebraMap R[X] Y.B X

theorem exists_of_finite {S : Type} [CommRing S] [IsDomain S] [Algebra R S]
    [Algebra R[X] S] [IsScalarTower R R[X] S] [Algebra.IsIntegral R[X] S] [FaithfulSMul R[X] S] {t : Set S}
    (fin : t.Finite) : ∃ (Y : Cover R) (j : Y.B →ₐ[R] S), Function.Injective j ∧
      j Y.x = algebraMap R[X] S X ∧ (∀ f ∈ t, ∃ g, j g = f) ∧ (∀ f g, IsCoprime (j f) (j g) → IsCoprime f g) ∧
      j.toRingHom.IsIntegral := by
  let B := Algebra.adjoin R[X] t
  have : Module.Finite R[X] B := Algebra.finite_adjoin_of_finite_of_isIntegral fin fun f _ =>
    Algebra.IsIntegral.isIntegral f
  have : FaithfulSMul R[X] B := (faithfulSMul_iff_algebraMap_injective ..).2 fun _ _ h =>
    FaithfulSMul.algebraMap_injective R[X] S (congrArg Subtype.val h)
  have int : Algebra.IsIntegral B S := .tower_top R[X]
  refine ⟨⟨B⟩, B.val.restrictScalars R, Subtype.val_injective, rfl,
    fun f hf => ⟨⟨f, Algebra.subset_adjoin hf⟩, rfl⟩, fun (f g : B) h => ?_, int.1⟩
  rw [← Ideal.isCoprime_span_singleton_iff, Ideal.isCoprime_iff_sup_eq] at h ⊢
  refine (Ideal.map_eq_top_iff (algebraMap B S) Subtype.val_injective int.1).1 ?_
  simpa only [Ideal.map_sup, Ideal.map_span, Set.image_singleton] using! h

end Cover

variable {ℓ : ℕ} [Fact ℓ.Prime] {n : Type} [Fintype n] [DecidableEq n] {ρ : GalK ℚ_[ℓ] →* Matrix n n ℤ_[ℓ]}
  {w : ℕ}

end FontaineMazurTheory.DeRham.Kummer
