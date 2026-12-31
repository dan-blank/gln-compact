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
def IsAdmissibleRepresentation₂ (ρ : X.F → A) : Prop := IsAdmissibleFunction O ρ ∧ ρ 1 = 1 ∧ ∀ x ∈ O, ∀ y ∈ O, ρ (x * y) = ρ x * ρ y
variable (ρ : X.F → End ℂ_[p] W)
def IsAdmissibleCocycle (c : X.F → W) : Prop := IsAdmissibleFunction O c ∧ ∀ x ∈ O, ∀ y ∈ O, c (x * y) = c x + ρ x (c y)
def Bd (c : X.F → W) : Prop := ∃ w, ∀ y ∈ O, c y = ρ y w - w
def IsSemisimpleConjugatingPair (z : (End ℂ_[p] W)ˣ) : Prop := IsAdmissibleRepresentation₂ O ρ ∧ z.1.IsSemisimple ∧ Tr ζ O ρ fun y => z * ρ y * z.inv
def IsInnerPart (z : (End ℂ_[p] W)ˣ) : Prop := IsSemisimpleConjugatingPair ζ O ρ z ∧ ∀ O' ≤ O, ∀ c c', IsAdmissibleCocycle O' ρ c → Tr ζ O' c c' → Bd O' ρ fun y => z.inv (c' y) - c y
end
def ForallProfiniteGroup (T : ∀ (p : ℕ) [Fact p.Prime] (Γ : Type) [Group Γ] [TopologicalSpace Γ], Prop) : Prop := ∀ (p : ℕ) [Fact p.Prime] (Γ : Type) [Group Γ] [TopologicalSpace Γ] [Pf Γ], T p Γ
def K1 : Prop := ForallProfiniteGroup fun p _ Γ _ _ => (1 ∈ MatrixCoefficientGerms p Γ ∧ ∀ f ∈ MatrixCoefficientGerms p Γ, (f ·⁻¹) ∈ MatrixCoefficientGerms p Γ ∧ (∀ h, h =ᶠ[𝓝 1] f → h ∈ MatrixCoefficientGerms p Γ) ∧ ∀ h ∈ MatrixCoefficientGerms p Γ, f * h ∈ MatrixCoefficientGerms p Γ) ∧
  (∀ J : Subgroup Γ, J.Normal → ∀ f ∈ MatrixCoefficientGerms p Γ, IsLocallyInvariantUnder J f → f ∈ Submodule.span ℂ_[p] {h | ∃ (m : ℕ) (ρ : Γ →* Matrix (Fin m) (Fin m) ℚ_[p]) (i k : _), Continuous ρ ∧ (∀ᶠ x in 𝓝 1, x ∈ J → ρ x = 1) ∧ h =ᶠ[𝓝 1] fun e => algebraMap _ _ (ρ e i k)}) ∧
  (∀ (m : ℕ) (ρ : Γ → Matrix (Fin m) (Fin m) ℚ_[p]), IsOpenSubgroupRepresentation ρ → ∃ (k : ℕ) (r : Γ →* Matrix (Fin k) (Fin k) ℚ_[p]) (A : Matrix (Fin k) (Fin m) ℚ_[p]) (B : Matrix (Fin m) (Fin k) ℚ_[p]), Continuous r ∧ B * A = 1 ∧ ∀ᶠ e in 𝓝 1, A * ρ e = r e * A ∧ ρ e * B = B * r e) ∧
  ∀ (B : Type) [Group B] [TopologicalSpace B] [Pf B] (q : Γ →* B), Continuous q → (∀ f ∈ MatrixCoefficientGerms p B, f ∘ q ∈ MatrixCoefficientGerms p Γ) ∧ (∀ ζ, IsSemisimplePoint (p := p) ζ → IsSemisimplePoint (ζ ∘ₗ LinearMap.funLeft _ _ q)) ∧
    (Function.Surjective q → ∀ f ∈ MatrixCoefficientGerms p Γ, IsLocallyInvariantUnder q.ker f → ∃ h ∈ MatrixCoefficientGerms p B, f =ᶠ[𝓝 1] h ∘ q)
def K2 : Prop := ForallProfiniteGroup fun p _ Γ _ _ => ∀ ζ (ι : Type) [Fintype ι] [DecidableEq ι] (ρ : Γ → Matrix ι ι ℚ_[p]), IsSemisimplePoint ζ → IsOpenSubgroupRepresentation ρ → (∀ i k, (fun e => algebraMap _ _ (ρ e i k)) ∈ MatrixCoefficientGerms p Γ) ∧
  mz ζ ρ * mz ζ (ρ ·⁻¹) = 1 ∧ End.IsSemisimple (toLin' (mz ζ ρ))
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
def CocyclesFromValues₂ : Prop := ForallOpenSubgroupOddPrime fun p _ g n X O => ∃ (x : Fin (O.toSubgroup.index * (2 * g + n - 2) + 2) → O) (d : Fin (O.toSubgroup.index * (2 * g + n - 2) + 2) → O →₀ ℤ), ∀ (W : Type) [AddCommGroup W] [Module ℂ_[p] W] (ρ : X.F → End ℂ_[p] W) δ, IsAdmissibleRepresentation₂ O ρ →
  (δ = fun i => (d i).sum fun y r => r • ρ y) → (∀ w : _ → W, ∑ i, δ i (w i) = 0 ↔ ∃ c, IsAdmissibleCocycle O ρ c ∧ ∀ i, c (x i) = w i) ∧ (∀ l : Dual ℂ_[p] W, (∀ i, l ∘ₗ δ i = 0) → ∀ y ∈ O, l ∘ₗ ρ y = l) ∧
    ∀ c, IsAdmissibleCocycle O ρ c → (∀ i, c (x i) = 0) → ∀ y ∈ O, c y = 0
end ProPGrothendieck.IR.J2
