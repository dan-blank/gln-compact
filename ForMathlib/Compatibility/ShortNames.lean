module

public import Mathlib
public import ForMathlib.Compatibility.Statements

public section


namespace MvPolynomial
export CompatibilityTheory.MvPolynomial (coeff_add coeff_zero)
end MvPolynomial

attribute [instance] Prop.linearOrder

attribute [simp] Finset.min_eq_top Nat.primeFactorsList_count_eq Representation.isTrivial_def
  mfderiv_eq_fderiv

@[expose] section
alias AlgebraicGeometry.IsSmooth := AlgebraicGeometry.Smooth
alias AlgebraicGeometry.Scheme.Cover.Hom.app := CategoryTheory.PreZeroHypercover.Hom.h₀
alias AlgebraicGeometry.Scheme.Cover.Hom.comp := CategoryTheory.PreZeroHypercover.Hom.comp
alias AlgebraicGeometry.Scheme.Cover.Hom.id := CategoryTheory.PreZeroHypercover.Hom.id
alias AlgebraicGeometry.Scheme.Cover.Hom.idx := CategoryTheory.PreZeroHypercover.Hom.s₀
alias BilinForm.toMatrix := LinearMap.BilinForm.toMatrix
alias CategoryTheory.Limits.Fan.IsLimit.desc := CategoryTheory.Limits.Fan.IsLimit.lift
end

theorem AlgebraicGeometry.Scheme.Cover.Hom.w.{v, u} {C : Type u} [CategoryTheory.Category.{v, u} C] {S : C} {E : CategoryTheory.PreZeroHypercover S} {F : CategoryTheory.PreZeroHypercover S} (self : CategoryTheory.PreZeroHypercover.Hom E F) (i : CategoryTheory.PreZeroHypercover.I₀ E) : CategoryTheory.CategoryStruct.comp (CategoryTheory.PreZeroHypercover.Hom.h₀ self i) (CategoryTheory.PreZeroHypercover.f F (CategoryTheory.PreZeroHypercover.Hom.s₀ self i)) = CategoryTheory.PreZeroHypercover.f E i := by
  apply _root_.CategoryTheory.PreZeroHypercover.Hom.w₀ <;> assumption

theorem AlgebraicGeometry.Scheme.Cover.id_app.{v, u} {C : Type u} [CategoryTheory.Category.{v, u} C] {S : C} (E : CategoryTheory.PreZeroHypercover S) (x__ : CategoryTheory.PreZeroHypercover.I₀ E) : CategoryTheory.PreZeroHypercover.Hom.h₀ (CategoryTheory.CategoryStruct.id E) x__ = CategoryTheory.CategoryStruct.id (CategoryTheory.PreZeroHypercover.X E x__) := by
  apply _root_.CategoryTheory.PreZeroHypercover.id_h₀ <;> assumption

theorem AlgebraicGeometry.UniversallyClosed.out {X Y : AlgebraicGeometry.Scheme} {f : X ⟶ Y} [self : AlgebraicGeometry.UniversallyClosed f] : CategoryTheory.MorphismProperty.universally (AlgebraicGeometry.topologically @IsClosedMap) f := by
  apply _root_.AlgebraicGeometry.UniversallyClosed.universally_isClosedMap <;> assumption

theorem AlgebraicGeometry.UniversallyOpen.out {X Y : AlgebraicGeometry.Scheme} {f : X ⟶ Y} [self : AlgebraicGeometry.UniversallyOpen f] : CategoryTheory.MorphismProperty.universally (AlgebraicGeometry.topologically @IsOpenMap) f := by
  apply _root_.AlgebraicGeometry.UniversallyOpen.universally_isOpenMap <;> assumption

theorem BilinForm.toMatrix_apply.{u_1, u_2, u_5} {R₁ : Type u_1} {M₁ : Type u_2} [CommSemiring R₁] [AddCommMonoid M₁] [Module R₁ M₁] {n : Type u_5} [Fintype n] [DecidableEq n] (b : Module.Basis n R₁ M₁) (B : LinearMap.BilinForm R₁ M₁) (i j : n) : (LinearMap.BilinForm.toMatrix b : LinearMap.BilinForm R₁ M₁ → Matrix n n R₁) B i j = ((B : M₁ → M₁ →ₗ[R₁] R₁) ((b : n → M₁) i) : M₁ → R₁) ((b : n → M₁) j) := by
  apply _root_.LinearMap.BilinForm.toMatrix_apply <;> assumption

theorem CategoryTheory.CategoryOfElements.costructuredArrowULiftYonedaEquivalence_inverse_obj.{w, v, u} {C : Type u} [CategoryTheory.Category.{v, u} C] (F : CategoryTheory.Functor Cᵒᵖ (Type (max w v))) (X : CategoryTheory.CostructuredArrow CategoryTheory.uliftYoneda.{w, v, u} F) : CategoryTheory.Functor.obj (CategoryTheory.Equivalence.inverse (CategoryTheory.CategoryOfElements.costructuredArrowULiftYonedaEquivalence F)) X = Opposite.op (CategoryTheory.Functor.elementsMk F (Opposite.op (CategoryTheory.CostructuredArrow.left X)) ((CategoryTheory.uliftYonedaEquiv : (CategoryTheory.Functor.obj CategoryTheory.uliftYoneda.{w, v, u} (CategoryTheory.CostructuredArrow.left X) ⟶ F) → CategoryTheory.Functor.obj F (Opposite.op (CategoryTheory.CostructuredArrow.left X))) (CategoryTheory.CostructuredArrow.hom X))) := by
  apply _root_.CategoryTheory.Functor.Elements.costructuredArrowULiftYonedaEquivalence_inverse_obj <;> assumption

theorem CategoryTheory.CategoryOfElements.costructuredArrowYonedaEquivalenceInverseπ_hom_app.{v, u} {C : Type u} [CategoryTheory.Category.{v, u} C] (F : CategoryTheory.Functor Cᵒᵖ (Type v)) (X : CategoryTheory.CostructuredArrow CategoryTheory.yoneda F) : CategoryTheory.NatTrans.app (CategoryTheory.Iso.hom (CategoryTheory.CategoryOfElements.costructuredArrowYonedaEquivalenceInverseπ F)) X = CategoryTheory.CategoryStruct.id (CategoryTheory.Comma.left X) := by
  apply _root_.CategoryTheory.Functor.Elements.costructuredArrowYonedaEquivalenceInverseπ_hom_app <;> assumption

theorem CategoryTheory.CategoryOfElements.costructuredArrowYonedaEquivalenceInverseπ_inv_app.{v, u} {C : Type u} [CategoryTheory.Category.{v, u} C] (F : CategoryTheory.Functor Cᵒᵖ (Type v)) (X : CategoryTheory.CostructuredArrow CategoryTheory.yoneda F) : CategoryTheory.NatTrans.app (CategoryTheory.Iso.inv (CategoryTheory.CategoryOfElements.costructuredArrowYonedaEquivalenceInverseπ F)) X = CategoryTheory.CategoryStruct.id (CategoryTheory.Comma.left X) := by
  apply _root_.CategoryTheory.Functor.Elements.costructuredArrowYonedaEquivalenceInverseπ_inv_app <;> assumption

theorem CategoryTheory.CategoryOfElements.costructuredArrowYonedaEquivalence_functor.{v, u} {C : Type u} [CategoryTheory.Category.{v, u} C] (F : CategoryTheory.Functor Cᵒᵖ (Type v)) : CategoryTheory.Equivalence.functor (CategoryTheory.CategoryOfElements.costructuredArrowYonedaEquivalence F) = CategoryTheory.CategoryOfElements.toCostructuredArrow F := by
  apply _root_.CategoryTheory.Functor.Elements.costructuredArrowYonedaEquivalence_functor <;> assumption

theorem CategoryTheory.CategoryOfElements.costructuredArrowYonedaEquivalence_inverse.{v, u} {C : Type u} [CategoryTheory.Category.{v, u} C] (F : CategoryTheory.Functor Cᵒᵖ (Type v)) : CategoryTheory.Equivalence.inverse (CategoryTheory.CategoryOfElements.costructuredArrowYonedaEquivalence F) = CategoryTheory.Functor.rightOp (CategoryTheory.CategoryOfElements.fromCostructuredArrow F) := by
  apply _root_.CategoryTheory.Functor.Elements.costructuredArrowYonedaEquivalence_inverse <;> assumption

theorem CategoryTheory.CategoryOfElements.structuredArrowEquivalence_functor.{w, v, u} {C : Type u} [CategoryTheory.Category.{v, u} C] (F : CategoryTheory.Functor C (Type w)) : CategoryTheory.Equivalence.functor (CategoryTheory.CategoryOfElements.structuredArrowEquivalence F) = CategoryTheory.CategoryOfElements.toStructuredArrow F := by
  apply _root_.CategoryTheory.Functor.Elements.structuredArrowEquivalence_functor <;> assumption

theorem CategoryTheory.CategoryOfElements.structuredArrowEquivalence_inverse.{w, v, u} {C : Type u} [CategoryTheory.Category.{v, u} C] (F : CategoryTheory.Functor C (Type w)) : CategoryTheory.Equivalence.inverse (CategoryTheory.CategoryOfElements.structuredArrowEquivalence F) = CategoryTheory.CategoryOfElements.fromStructuredArrow F := by
  apply _root_.CategoryTheory.Functor.Elements.structuredArrowEquivalence_inverse <;> assumption

theorem CategoryTheory.CosimplicialObject.id_app.{v, u} (C : Type u) [CategoryTheory.Category.{v, u} C] (F : CategoryTheory.Functor SimplexCategory C) (X : SimplexCategory) : CategoryTheory.NatTrans.app (CategoryTheory.CategoryStruct.id F) X = CategoryTheory.CategoryStruct.id (CategoryTheory.Functor.obj F X) := by
  intros; simp

theorem CategoryTheory.Limits.colimit.pre_desc_assoc.{v₁, u₁, v₂, u₂, v, u} {J : Type u₁} [CategoryTheory.Category.{v₁, u₁} J] {K : Type u₂} [CategoryTheory.Category.{v₂, u₂} K] {C : Type u} [CategoryTheory.Category.{v, u} C] (F : CategoryTheory.Functor J C) [CategoryTheory.Limits.HasColimit F] (E : CategoryTheory.Functor K J) [CategoryTheory.Limits.HasColimit (CategoryTheory.Functor.comp E F)] (c : CategoryTheory.Limits.Cocone F) {Z : C} (h : CategoryTheory.Limits.Cocone.pt c ⟶ Z) : CategoryTheory.CategoryStruct.comp (CategoryTheory.Limits.colimit.pre F E) (CategoryTheory.CategoryStruct.comp (CategoryTheory.Limits.colimit.desc F c) h) = CategoryTheory.CategoryStruct.comp (CategoryTheory.Limits.colimit.desc (CategoryTheory.Functor.comp E F) (CategoryTheory.Limits.Cocone.whisker E c)) h := by
  intros; ext; simp_all

theorem CharP.pi.{u, v} (ι : Type u) [hi : Nonempty ι] (R : Type v) [Semiring R] (p : ℕ) [CharP R p] : CharP (ι → R) p := by
  intros; infer_instance

protected theorem InvImage.trans.{u_1, u_2} {α : Sort u_1} {β : Sort u_2} (r : β → β → Prop) (f : α → β) [IsTrans β r] : IsTrans α (InvImage r f) := by
  apply _root_.InvImage.isTrans <;> assumption

theorem IsLocalization.integerNormalization_map_to_map.{u_1, u_2} {R : Type u_1} [CommRing R] (M : Submonoid R) {S : Type u_2} [CommRing S] [Algebra R S] [IsLocalization M S] (p : Polynomial S) : ∃ (b : ↥M), Polynomial.map (Algebra.algebraMap R S) (IsLocalization.integerNormalization M p) = (↑b : R) • p := by
  intros; simpa using _root_.IsLocalization.integerNormalization_spec ..

theorem IsRefl.swap.{u} {α : Type u} (r : α → α → Prop) [Std.Refl r] : Std.Refl (Function.swap r) := by
  apply _root_.Std.Refl.swap <;> assumption

theorem List.Chain.imp.{u_1} {α : Type u_1} {R S : α → α → Prop} {l : List α} (H : ∀ ⦃a b : α⦄, R a b → S a b) (p : List.IsChain R l) : List.IsChain S l := by
  apply _root_.List.IsChain.imp <;> assumption

theorem List.Vector.finite.{u_1} {α : Type u_1} [Finite α] {n : ℕ} : Finite (List.Vector α n) := by
  intros; infer_instance

theorem Matrix.charP.{u_1, u_2} {n : Type u_1} {R : Type u_2} [AddMonoidWithOne R] [DecidableEq n] [Nonempty n] (p : ℕ) [CharP R p] : CharP (Matrix n n R) p := by
  intros; infer_instance

theorem Ordinal.succ_ne_zero.{u_1} (o : Ordinal.{u_1}) : Order.succ o ≠ (0 : Ordinal.{u_1}) := by
  intros; simp

theorem Transitive.comap.{u_1, u_2} {α : Type u_1} {β : Type u_2} {r : β → β → Prop} [IsTrans β r] (f : α → β) : IsTrans α (Function.onFun r f) := by
  apply _root_.IsTrans.comap <;> assumption

theorem UpperHalfPlane.ext' {a b : UpperHalfPlane} (hre : UpperHalfPlane.re a = UpperHalfPlane.re b) (him : UpperHalfPlane.im a = UpperHalfPlane.im b) : a = b := by
  apply _root_.UpperHalfPlane.ext_re_im <;> assumption

end
