import AutomorphicForms.GeneralLinear.GodementJacquet.LocalMeasures

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.GodementJacquet
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries
open GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory

section
variable {n : ℕ}
def OO (n : ℕ) : Subgroup (GL (Fin n) ℝ) := Subgroup.closure {o | transposeInverse₃ o = o}
abbrev Pol (n : ℕ) : Type := MvPolynomial (Fin n × Fin n) ℂ
def evM (P : Pol n) (x : Matrix (Fin n) (Fin n) ℝ) : ℂ := MvPolynomial.eval (fun p => (x p.1 p.2 : ℂ)) P
def HasDiagonalSignType (ε : ℕ → ℕ) (u : GL (Fin n) ℝ → ℂ) : Prop := ∀ (t : Fin n → ℝˣ) o, (∀ i, ‖(t i).val‖ = 1) → transposeInverse₃ o = o →
  u (dg t * o) = (∏ i : Fin n, ((t i).val : ℂ) ^ ε i) * u o
def Bd (c : ℕ → ℕ × ℂ) : Prop := ∃ C : ℝ, ∀ i, |(c i).2.re| ≤ C
def HasDerivativeGrowthBound (r N : ℕ) (B : ℝ) (Φ : GL (Fin n) ℝ → ℂ) : Prop := ∀ w : List (Fin n × Fin n), w.length ≤ N → ∀ g (C : ℝ), 1 ≤ C → HasEntriesBoundedBy C g →
  ‖wd w Φ g‖ ≤ B * C ^ r
def HasUniformModerateGrowth₂ (r : ℕ) (Φ : GL (Fin n) ℝ → ℂ) : Prop := IsSmoothOnRealGroup Φ ∧ ∀ N, ∃ B, HasDerivativeGrowthBound r N B Φ
def Bump (l : ℕ) (F : (Fin l → ℝ) → ℂ) : Prop := ContDiff ℝ (⊤ : ℕ∞) F ∧ ∀ ξ, F ξ ≠ 0 → ‖ξ - fun a => if a.val + 1 = l then 1 else 0‖ ≤ 1 / 2
def Eqz (l : ℕ) (Φ : GL (Fin n) ℝ → ℂ) : Prop := ∀ l', l ≤ l' → l' < n → ∀ (x : Fin l' → ℝ) g,
  Φ (col l' x * g) = exp (2 * Real.pi * I * (lastEntry x : ℝ)) * Φ g
def Low (p : ℕ) (γ : GL (Fin n) ℝ) : Prop := ∀ a b : Fin n, (a < b ∨ p ≤ a.val) → γ.val a b = if a = b then 1 else 0
def HasBoundedCellSupport (l : ℕ) (f : GL (Fin n) ℝ → ℂ) : Prop := ∃ R, ∀ z, IsUnipotentTrivialColumns₂ l z → f (wl n * z) ≠ 0 → HasEntriesBoundedBy R z
structure Inv (V : Set (GL (Fin n) ℝ → ℂ)) (l : ℕ) (T : (GL (Fin n) ℝ → ℂ) → GL (Fin n) ℝ → ℂ) : Prop where
  lin : ∀ f ∈ V, ∀ f' ∈ V, ∀ c : ℂ, T (c • f + f') = c • T f + T f'
  rt : ∀ f y g, T (fun x => f (x * y)) g = T f (g * y)
  bd : ∃ r M, ∀ N, ∃ A, ∀ f ∈ V, HasUniformModerateGrowth₂ r (T f) ∧ ∀ B, HasOrthogonalDerivativeBound (N + M) f B → HasDerivativeGrowthBound r N (A * B) (T f)
  eq : ∀ f ∈ V, Eqz l (T f)
  low : ∃ ω : GL (Fin n) ℝ → ℂ, ContinuousOn ω {γ | Low (l - 1) γ} ∧ ω 1 = 1 ∧ ∀ f ∈ V, HasBoundedCellSupport l f → ∀ γ, Low (l - 1) γ → T f γ = ω γ * T f 1
  zero : ∀ f ∈ V, (∀ z, IsUnipotentTrivialColumns₂ l z → f (wl n * z) = 0) → T f 1 = 0
  pos : ∀ f ∈ V, HasBoundedCellSupport l f → (∀ z, IsUnipotentTrivialColumns₂ l z → 0 ≤ (exp (-(2 * Real.pi * I * (sup 0 z : ℝ))) * f (wl n * z)).re) →
    0 ≤ (T f 1).re ∧ (0 < (f (wl n)).re → 0 < (T f 1).re)
end

def St_lcR : Prop := (∀ n (o : GL (Fin n) ℝ), o ∈ OO n ↔ transposeInverse₃ o = o) ∧ Lc volume OO PolynomialGaussianFunctions
def St_ext : Prop := ∀ (n : ℕ) (c : ℕ → ℕ × ℂ), (Bd c → IsModerateCharacterFamily fun i => realQuasiCharacter₂ (c i)) ∧ (Submodule.span ℂ (SmoothRealPrincipalSeries n c) : Set _) = SmoothRealPrincipalSeries n c ∧
  (∀ f ∈ SmoothRealPrincipalSeries n c, HasDiagonalSignType (fun i => (c i).1) f) ∧ ∀ P : Pol n, HasDiagonalSignType (fun i => (c i).1) (fun o => evM P o.val) →
    ∃ f ∈ SmoothRealPrincipalSeries n c, ∀ o, transposeInverse₃ o = o → f o = evM P o.val
def DifferentiationUnderIntegralGL : Prop := ∀ (n : ℕ) (X : Type) [MeasurableSpace X] (μ : Measure X) (F : X → GL (Fin n) ℝ → ℂ), (∀ x, IsSmoothOnRealGroup (F x)) →
  (∀ w g, AEStronglyMeasurable (fun x => wd w (F x) g) μ) →
  (∀ w (C : ℝ), ∃ b, Integrable b μ ∧ ∀ x g, HasEntriesBoundedBy C g → ‖wd w (F x) g‖ ≤ b x) →
  IsSmoothOnRealGroup (fun g => ∫ x, F x g ∂μ) ∧ ∀ w g, wd w (fun g => ∫ x, F x g ∂μ) g = ∫ x, wd w (F x) g ∂μ
def ConvolutionDerivativeBound : Prop := ∀ (n : ℕ) c (β : Mx n ℝ → ℂ) (N : ℕ), Bd c → Cpt β → ContDiff ℝ (⊤ : ℕ∞) β → ∃ A : ℝ, ∀ f ∈ SmoothRealPrincipalSeries n c, ∀ f' (B : ℝ),
  Cnv volume (MonoidHom.id _) β f f' → HasOrthogonalDerivativeBound 0 f B → HasOrthogonalDerivativeBound N f' (A * B)
end GeneralLinearForms.GodementJacquet
