module

public import Mathlib
public import ForMathlib.Compatibility.Declarations

public section

set_option linter.unusedVariables false
set_option linter.deprecated false
set_option linter.overlappingInstances false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSimpArgs false

attribute [ext (iff := false) 1100] CompatibilityTheory.MvPolynomial.ext

theorem CompatibilityTheory.PresheafOfModules.whiskerRight_app.{v_1, u_1} {C : Type u_1} [CategoryTheory.Category.{v_1, u_1} C] {R : CategoryTheory.Functor Cᵒᵖ CommRingCat} {M₁ M₂ : PresheafOfModules (CategoryTheory.Functor.comp R (CategoryTheory.forget₂ CommRingCat RingCat))} (f : M₁ ⟶ M₂) (M₃ : PresheafOfModules (CategoryTheory.Functor.comp R (CategoryTheory.forget₂ CommRingCat RingCat))) (X : Cᵒᵖ) : PresheafOfModules.Hom.app (CategoryTheory.MonoidalCategoryStruct.whiskerRight f M₃) X = CategoryTheory.MonoidalCategoryStruct.whiskerRight (PresheafOfModules.Hom.app f X) (PresheafOfModules.obj M₃ X) := by
  rfl

@[instance] theorem Ring.HasFiniteQuotients.instOfIsDomainOfFiniteInt.{u_1} {R : Type u_1} [CommRing R] [IsDomain R] [Module.Finite ℤ R] : Ring.HasFiniteQuotients R := by
  exact .of_module_finite ℤ R

open scoped ComplexOrder in
theorem CompatibilityTheory.Matrix.PosSemidef.dotProduct_mulVec_zero_iff.{u_1, u_2} {𝕜 : Type u_1} {n : Type u_2} [RCLike 𝕜] [Fintype n] {A : Matrix n n 𝕜} (hA : Matrix.PosSemidef A) (x : n → 𝕜) : Star.star x ⬝ᵥ Matrix.mulVec A x = (0 : 𝕜) ↔ Matrix.mulVec A x = (0 : n → 𝕜) := by
  apply _root_.Matrix.PosSemidef.dotProduct_mulVec_zero_iff <;> assumption

theorem CompatibilityTheory.MeasureTheory.Lp.eLpNorm_lim_le_liminf_eLpNorm.{u_1, u_2} {α : Type u_1} {E : Type u_2} {m : MeasurableSpace α} {p : ENNReal} {μ : MeasureTheory.Measure α} [SeminormedAddGroup E] {f : ℕ → α → E} (hf : ∀ (n : ℕ), MeasureTheory.AEStronglyMeasurable (f n) μ) (f_lim : α → E) (h_lim : ∀ᵐ (x : α) ∂μ, Filter.Tendsto (fun (n : ℕ) => f n x) Filter.atTop (nhds (f_lim x))) : MeasureTheory.eLpNorm f_lim p μ ≤ Filter.liminf (fun (n : ℕ) => MeasureTheory.eLpNorm (f n) p μ) Filter.atTop := by
  exact _root_.MeasureTheory.Lp.eLpNorm_lim_le_liminf_eLpNorm hf f_lim (aestronglyMeasurable_of_tendsto_ae Filter.atTop hf h_lim) h_lim

theorem CompatibilityTheory.IsSeparable.of_algHom.{u_1, u_3, u_4} {F : Type u_1} [Field F] {E : Type u_3} {E' : Type u_4} [Field E] [Field E'] [Algebra F E] [Algebra F E'] (f : E →ₐ[F] E') {x : E} (h : IsSeparable F ((f : E → E') x)) : IsSeparable F x := by
  exact _root_.IsSeparable.of_algHom F f h

@[elab_as_elim] theorem CompatibilityTheory.IsBaseChange.inductionOn.{v₁, v₂, v₃, u_1} {R : Type u_1} {M : Type v₁} {N : Type v₂} {S : Type v₃} [AddCommMonoid M] [AddCommMonoid N] [CommSemiring R] [CommSemiring S] [Algebra R S] [Module R M] [Module R N] [Module S N] [IsScalarTower R S N] {f : M →ₗ[R] N} (h : IsBaseChange S f) (x : N) (motive : N → Prop) (zero : motive (0 : N)) (tmul : ∀ (m : M), motive ((f : M → N) m)) (smul : ∀ (s : S) (n : N), motive n → motive (s • n)) (add : ∀ (n₁ n₂ : N), motive n₁ → motive n₂ → motive (n₁ + n₂)) : motive x := by
  exact _root_.IsBaseChange.inductionOn h x tmul smul add

@[elab_as_elim] theorem CompatibilityTheory.IsTensorProduct.inductionOn.{u_1, u_2, u_3, u_4} {R : Type u_1} [CommSemiring R] {M₁ : Type u_2} {M₂ : Type u_3} {M : Type u_4} [AddCommMonoid M₁] [AddCommMonoid M₂] [AddCommMonoid M] [Module R M₁] [Module R M₂] [Module R M] {f : M₁ →ₗ[R] M₂ →ₗ[R] M} (h : IsTensorProduct f) {motive : M → Prop} (m : M) (zero : motive (0 : M)) (tmul : ∀ (x : M₁) (y : M₂), motive (((f : M₁ → M₂ →ₗ[R] M) x : M₂ → M) y)) (add : ∀ (x y : M), motive x → motive y → motive (x + y)) : motive m := by
  exact _root_.IsTensorProduct.inductionOn h m tmul add

theorem CompatibilityTheory.IsNonarchimedean.apply_natCast_le_one.{u_1, u_2, u_3} {R : Type u_1} [Semiring R] [LinearOrder R] {F : Type u_2} {α : Type u_3} [AddMonoidWithOne α] [FunLike F α R] [ZeroHomClass F α R] [NonnegHomClass F α R] [OneHomClass F α R] {f : F} (hna : IsNonarchimedean (⇑f : α → R)) {n : ℕ} : (f : α → R) (↑n : α) ≤ (1 : R) := by
  exact _root_.IsNonarchimedean.apply_natCast_le_one (by rw [map_zero]; exact apply_nonneg f 1) (map_one f) hna

@[simp 1100] theorem CompatibilityTheory.MonomialOrder.coeff_degree_eq_zero_iff.{u_1, u_2} {σ : Type u_1} {m : MonomialOrder σ} {R : Type u_2} [CommSemiring R] {f : MvPolynomial σ R} : MvPolynomial.coeff (MonomialOrder.degree m f) f = (0 : R) ↔ f = (0 : MvPolynomial σ R) := by
  apply _root_.MonomialOrder.coeff_degree_eq_zero_iff <;> assumption

theorem CompatibilityTheory.MonomialOrder.coeff_mul_of_add_of_degree_le.{u_1, u_2} {σ : Type u_1} {m : MonomialOrder σ} {R : Type u_2} [CommSemiring R] {f g : MvPolynomial σ R} {a b : σ →₀ ℕ} (ha : (MonomialOrder.toSyn m : (σ →₀ ℕ) → MonomialOrder.syn m) (MonomialOrder.degree m f) ≤ (MonomialOrder.toSyn m : (σ →₀ ℕ) → MonomialOrder.syn m) a) (hb : (MonomialOrder.toSyn m : (σ →₀ ℕ) → MonomialOrder.syn m) (MonomialOrder.degree m g) ≤ (MonomialOrder.toSyn m : (σ →₀ ℕ) → MonomialOrder.syn m) b) : MvPolynomial.coeff (a + b) (f * g) = MvPolynomial.coeff a f * MvPolynomial.coeff b g := by
  apply _root_.MonomialOrder.coeff_mul_of_add_of_degree_le <;> assumption

theorem CompatibilityTheory.MvPolynomial.IsWeightedHomogeneous.coeff_eq_zero.{u_1, u_2, u_3} {R : Type u_1} {M : Type u_2} [CommSemiring R] {σ : Type u_3} [AddCommMonoid M] {φ : MvPolynomial σ R} {n : M} {w : σ → M} (hφ : MvPolynomial.IsWeightedHomogeneous w φ n) (d : σ →₀ ℕ) (hd : (Finsupp.weight w : (σ →₀ ℕ) → M) d ≠ n) : MvPolynomial.coeff d φ = (0 : R) := by
  exact _root_.MvPolynomial.IsWeightedHomogeneous.coeff_eq_zero hφ d hd

@[elab_as_elim, induction_eliminator] protected theorem CompatibilityTheory.FreeGroup.induction_on.{u} {α : Type u} {C : FreeGroup α → Prop} (z : FreeGroup α) (C1 : C (1 : FreeGroup α)) (of : ∀ (x : α), C (FreeGroup.of x)) (inv_of : ∀ (x : α), C (FreeGroup.of x) → C (FreeGroup.of x)⁻¹) (mul : ∀ (x y : FreeGroup α), C x → C y → C (x * y)) : C z := by
  exact _root_.FreeGroup.induction_on z C1 of inv_of mul

@[elab_as_elim, induction_eliminator] protected theorem CompatibilityTheory.FreeRing.induction_on.{u} {α : Type u} {C : FreeRing α → Prop} (z : FreeRing α) (hn1 : C (-1 : FreeRing α)) (hb : ∀ (b : α), C (FreeRing.of b)) (ha : ∀ (x y : FreeRing α), C x → C y → C (x + y)) (hm : ∀ (x y : FreeRing α), C x → C y → C (x * y)) : C z := by
  exact _root_.FreeRing.induction_on z hn1 hb ha hm

theorem CompatibilityTheory.MeasureTheory.Measure.map_smul.{u_1, u_2, u_4} {α : Type u_1} {β : Type u_2} {mα : MeasurableSpace α} {mβ : MeasurableSpace β} {R : Type u_4} [SMul R ENNReal] [IsScalarTower R ENNReal ENNReal] (c : R) (μ : MeasureTheory.Measure α) (f : α → β) (hnew0 : AEMeasurable f μ := by first | assumption | fun_prop | measurability) : MeasureTheory.Measure.map f (c • μ) = c • MeasureTheory.Measure.map f μ := by
  apply _root_.MeasureTheory.Measure.map_smul <;> assumption

theorem CompatibilityTheory.MeasureTheory.eLpNorm_add_le.{u_1, u_3} {α : Type u_1} {ε : Type u_3} {m : MeasurableSpace α} [TopologicalSpace ε] [ESeminormedAddMonoid ε] [ContinuousAdd ε] {p : ENNReal} {μ : MeasureTheory.Measure α} {f g : α → ε} (hf : MeasureTheory.AEStronglyMeasurable f μ) (hg : MeasureTheory.AEStronglyMeasurable g μ) (hp1 : (1 : ENNReal) ≤ p) : MeasureTheory.eLpNorm (f + g) p μ ≤ MeasureTheory.eLpNorm f p μ + MeasureTheory.eLpNorm g p μ := by
  apply _root_.MeasureTheory.eLpNorm_add_le <;> assumption

end
