import AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.InertiaAction.Statements.OpenSubgroupRepresentation

noncomputable section
namespace ProPGrothendieck.IR.J2
open Filter Topology Matrix Multiplicative Module
open ProPGrothendieck.MarkedExtensions₂ (HyperbolicMarkedExtension Up)
open ProPGrothendieck.CuspidalExtension (KernelConj)
open ProPGrothendieck.MeasureValuedCocycles (Pf)
open ProPGrothendieck.SurfaceGroupOuterActions (bc)
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
open scoped Kronecker
section
variable {p : ℕ} [Fact p.Prime] {g n : ℕ} {X : HyperbolicMarkedExtension p g n} (ζ : (X.E → ℂ_[p]) →ₗ[ℂ_[p]] ℂ_[p]) (O : OpenSubgroup X.F)
  {W A : Type} [AddCommGroup W] [Module ℂ_[p] W] [Ring A] [Algebra ℂ_[p] A]
def FunctionalOperator : End ℂ_[p] (X.F → ℂ_[p]) := LinearMap.pi fun y => ζ ∘ₗ LinearMap.funLeft _ _ (KernelConj X.M · y)
def IsStableFunctionSpace₂ (S : Submodule ℚ_[p] (X.F → ℚ_[p])) : Prop := FiniteDimensional ℚ_[p] S ∧ (∀ f ∈ S, Continuous f ∧ (∀ y ∉ O, f y = 0) ∧ ∀ x ∈ O, (f <| x * ·) ∈ S ∧ (f <| · * x) ∈ S) ∧ ∀ᶠ e in 𝓝 1, ∀ f ∈ S, f ∘ KernelConj X.M e ∈ S
def HasCoordinatesInSpan (S : Submodule ℚ_[p] (X.F → ℚ_[p])) (c : X.F → W) : Prop := ∀ l : Dual ℂ_[p] W, (O : Set X.F).indicator (l ∘ c) ∈ Submodule.span ℂ_[p] ((algebraMap _ _ ∘ ·) '' (S : Set (X.F → ℚ_[p])))
def IsAdmissibleFunction (c : X.F → W) : Prop := Module.Finite ℂ_[p] W ∧ ∃ S, IsStableFunctionSpace₂ O S ∧ HasCoordinatesInSpan O S c
def Tr (c c' : X.F → W) : Prop := ∀ l : Dual ℂ_[p] W, ∀ y ∈ O, l (c' y) = FunctionalOperator ζ (l ∘ c) y
variable (ρ : X.F → End ℂ_[p] W)
end
def ForallOpenSubgroupOddPrime (T : ∀ (p : ℕ) [Fact p.Prime] (g n : ℕ) (X : HyperbolicMarkedExtension p g n), OpenSubgroup X.F → Prop) : Prop := ∀ (p : ℕ) [Fact p.Prime] g n X O, p ≠ 2 → T p g n X O
def ForallFunctionalAndModule (T : ∀ (p : ℕ) [Fact p.Prime] (g n : ℕ) (X : HyperbolicMarkedExtension p g n), ((X.E → ℂ_[p]) →ₗ[ℂ_[p]] ℂ_[p]) → OpenSubgroup X.F → ∀ (W : Type) [AddCommGroup W] [Module ℂ_[p] W], Prop) : Prop :=
  ForallOpenSubgroupOddPrime fun p _ g n X O => ∀ ζ (W : Type) [AddCommGroup W] [Module ℂ_[p] W], IsSemisimplePoint ζ → T p g n X ζ O W
def K3 : Prop := ForallOpenSubgroupOddPrime fun p _ _ _ X O => ∀ (W W' W'' : Type) [AddCommGroup W] [Module ℂ_[p] W] [AddCommGroup W'] [Module ℂ_[p] W'] [AddCommGroup W''] [Module ℂ_[p] W''] [Module.Finite ℂ_[p] W''] (c : X.F → W) (c' : X.F → W'),
  (∀ d : X.F → W'', (IsLocallyConstant (fun y : O => d y) ∨ ∀ l : Dual ℂ_[p] W'', IsAdmissibleFunction O (l ∘ d)) → IsAdmissibleFunction O d) ∧ (IsAdmissibleFunction O c → (∀ O' ≤ O, IsAdmissibleFunction O' c) ∧ IsAdmissibleFunction O (c ·⁻¹) ∧ (∀ u, (∀ y, KernelConj X.M u y ∈ O ↔ y ∈ O) → IsAdmissibleFunction O (c ∘ KernelConj X.M u)) ∧ (∀ l : Dual ℂ_[p] W, ContinuousOn (l ∘ c) O) ∧
    (IsAdmissibleFunction O c' → IsAdmissibleFunction O (fun y => (c y, c' y)) ∧ ∀ b : W →ₗ[ℂ_[p]] W' →ₗ[ℂ_[p]] W'', IsAdmissibleFunction O fun y => b (c y) (c' y)))
def K4 : Prop := ForallFunctionalAndModule fun p _ _ _ X ζ O W _ _ => ∀ c : X.F → W, IsAdmissibleFunction O c → (∀ l : Dual ℂ_[p] W, ∀ y ∈ O, (fun e => l (c (KernelConj X.M e y))) ∈ MatrixCoefficientGerms p X.E) ∧ (∃ c', Tr ζ O c c') ∧ (∀ c' S, Tr ζ O c c' → IsStableFunctionSpace₂ O S → HasCoordinatesInSpan O S c → HasCoordinatesInSpan O S c') ∧
  (∃ P : Polynomial ℂ_[p], P.Separable ∧ P.eval 0 ≠ 0 ∧ ∀ l : Dual ℂ_[p] W, ∀ y ∈ O, Polynomial.aeval (FunctionalOperator ζ) P (l ∘ c) y = 0) ∧
  ∀ (W' W'' : Type) [AddCommGroup W'] [Module ℂ_[p] W'] [AddCommGroup W''] [Module ℂ_[p] W''] (b : W →ₗ[ℂ_[p]] W' →ₗ[ℂ_[p]] W'') (d : X.F → W') c' d' (l : Dual ℂ_[p] W''), IsAdmissibleFunction O d → Tr ζ O c c' → Tr ζ O d d' →
    ∀ x ∈ O, ∀ y ∈ O, (ζ fun e => l (b (c (KernelConj X.M e x)) (d (KernelConj X.M e y)))) = l (b (c' x) (d' y))
end ProPGrothendieck.IR.J2
