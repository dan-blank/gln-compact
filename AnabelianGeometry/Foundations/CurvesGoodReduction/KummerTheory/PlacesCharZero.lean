import Mathlib
import AnabelianGeometry.Foundations.FinitenessOfRationalPoints.DivisorClasses.PlacesDegreeOne
import AnabelianGeometry.AbsoluteGrothendieckConjecture.FunctionFields.Divisors
import AnabelianGeometry.AbsoluteGrothendieckConjecture.FunctionFields.PrincipalDivisors

noncomputable section

namespace PadicSections
namespace V

section Cv
variable (k F : Type) [Field k] [Field F] [Algebra k F]

def ChosenTranscendentalElement (h : B.IsFunField k F) : F := Classical.choose h.2.1

theorem chosenTranscendentalElement_spec (h : B.IsFunField k F) : Transcendental k (ChosenTranscendentalElement k F h) ∧
    Algebra.IsAlgebraic (IntermediateField.adjoin k {ChosenTranscendentalElement k F h}) F :=
  Classical.choose_spec h.2.1

def RatFuncEmbedding₂ (h : B.IsFunField k F) : RatFunc k →ₐ[k] F :=
  RatFunc.liftAlgHom (Polynomial.aeval (ChosenTranscendentalElement k F h)) (by
    intro p hp
    simp only [Submonoid.mem_comap, mem_nonZeroDivisors_iff_ne_zero] at hp ⊢
    have := (chosenTranscendentalElement_spec k F h).1
    exact fun h0 => hp (by
      by_contra hne
      exact this ⟨p, hne, h0⟩))

theorem ratFuncEmbedding₂_X (h : B.IsFunField k F) : RatFuncEmbedding₂ k F h RatFunc.X = ChosenTranscendentalElement k F h := by
  unfold RatFuncEmbedding₂
  rw [← RatFunc.algebraMap_X, ← div_one (algebraMap _ (RatFunc k) Polynomial.X),
    ← map_one (algebraMap (Polynomial k) (RatFunc k)), RatFunc.liftAlgHom_apply_div]
  simp

theorem fieldRange_ratFuncEmbedding₂ (h : B.IsFunField k F) :
    (RatFuncEmbedding₂ k F h).fieldRange = IntermediateField.adjoin k {ChosenTranscendentalElement k F h} := by
  rw [AlgHom.fieldRange_eq_map, ← RatFunc.adjoin_X, IntermediateField.adjoin_map,
    Set.image_singleton, ratFuncEmbedding₂_X]

@[instance_reducible] def RatFuncAlgebra₂ (h : B.IsFunField k F) : Algebra (RatFunc k) F :=
  (RatFuncEmbedding₂ k F h).toRingHom.toAlgebra

theorem isScalarTower_ratFuncAlgebra (h : B.IsFunField k F) :
    @IsScalarTower k (RatFunc k) F _ (RatFuncAlgebra₂ k F h).toSMul _ := by
  let _ := RatFuncAlgebra₂ k F h
  exact IsScalarTower.of_algebraMap_eq fun c => ((RatFuncEmbedding₂ k F h).commutes c).symm

theorem isAlgebraic_ratFuncAlgebra (h : B.IsFunField k F) :
    @Algebra.IsAlgebraic (RatFunc k) F _ _ (RatFuncAlgebra₂ k F h) := by
  let _ := RatFuncAlgebra₂ k F h
  set E := IntermediateField.adjoin k {ChosenTranscendentalElement k F h} with hEdef
  have hR : E = (RatFuncEmbedding₂ k F h).fieldRange := (fieldRange_ratFuncEmbedding₂ k F h).symm
  have hmem : ∀ r : RatFunc k, RatFuncEmbedding₂ k F h r ∈ E := fun r => by
    rw [hR]; exact ⟨r, rfl⟩
  let f : RatFunc k →+* E := (RatFuncEmbedding₂ k F h).toRingHom.codRestrict E.toSubfield hmem
  have hf : Function.Surjective f := by
    rintro ⟨y, hy⟩
    rw [hR] at hy
    obtain ⟨r, rfl⟩ := hy
    exact ⟨r, rfl⟩
  have hE := (chosenTranscendentalElement_spec k F h).2
  refine ⟨fun a => ?_⟩
  exact IsAlgebraic.of_ringHom_of_comp_eq (f := f) (g := RingHom.id F)
    (hE.isAlgebraic a) hf Function.injective_id (by ext r; rfl)

theorem finiteDimensional_ratFuncAlgebra (h : B.IsFunField k F) :
    @FiniteDimensional (RatFunc k) F _ _ (RatFuncAlgebra₂ k F h).toModule := by
  let _ := RatFuncAlgebra₂ k F h
  have _ := isScalarTower_ratFuncAlgebra k F h
  have _ := isAlgebraic_ratFuncAlgebra k F h
  obtain ⟨S, hS⟩ := h.1
  have hint : ∀ x ∈ (S : Set F), IsIntegral (RatFunc k) x := fun x _ =>
    (Algebra.IsAlgebraic.isAlgebraic x).isIntegral
  have hfin := IntermediateField.finiteDimensional_adjoin hint
  have htop : IntermediateField.adjoin (RatFunc k) (S : Set F) = ⊤ := by
    rw [eq_top_iff]
    have h1 : (⊤ : IntermediateField k F) ≤
        (IntermediateField.adjoin (RatFunc k) (S : Set F)).restrictScalars k := by
      rw [← hS, IntermediateField.adjoin_le_iff]
      exact IntermediateField.subset_adjoin _ _
    intro y _
    exact h1 (IntermediateField.mem_top (x := y))
  rw [htop] at hfin
  exact (IntermediateField.topEquiv (F := RatFunc k) (E := F)).toLinearEquiv.finiteDimensional

end Cv

variable {k F : Type} [Field k] [CharZero k] [Field F] [Algebra k F]

theorem place_deg_eq_one_of_isAlgClosed₅ [IsAlgClosed k] (h : B.IsFunField k F) (V : B.HPlace k F) : V.deg = 1 := by
  let _ := RatFuncAlgebra₂ k F h
  have _ := finiteDimensional_ratFuncAlgebra k F h
  have _ := isScalarTower_ratFuncAlgebra k F h
  exact B.Bridge_degOne k F V

theorem exists_isDivOf_of_isAlgClosed [IsAlgClosed k] (h : B.IsFunField k F) (f : F) (hf : f ≠ 0) :
    ∃ D : B.HDiv k F, B.IsDivOf k F f D := by
  let _ := RatFuncAlgebra₂ k F h
  have _ := finiteDimensional_ratFuncAlgebra k F h
  have _ := isScalarTower_ratFuncAlgebra k F h
  have hfin := ((AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch.primitivePartOrderPPoint_holds (k := k) (F := F)).2.1 f).1
  refine ⟨Finsupp.ofSupportFinite (fun V : B.HPlace k F => AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch.ord V f) hfin, ?_⟩
  intro V t ht
  exact AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch.ord_spec V ((B.Bridge_isUnif_iff V t).1 ht) hf

end V
end PadicSections

end
