import Functoriality.SmallRank.LFunctions.RankinSelberg.DecayStatements
import Mathlib.Analysis.MellinTransform
import AlgebraicGeometry.CurvesAndAbelianSchemes.Proofs.OpenCommand
import Mathlib.Analysis.SpecialFunctions.Gamma.Deligne
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Topology.Order.MonotoneConvergence
import Functoriality.SmallRank.AutomorphicForms.WhittakerFunctions.Factorisation
section
open NumberField Matrix MeasureTheory Filter Topology Set
open scoped Classical Matrix.Norms.Operator ComplexConjugate ComplexOrder ENNReal
noncomputable section
namespace RankinSelbergTheory
open AutomorphicRepresentationsGL
open AutomorphicRepresentationsGL.Loc (cp)
open AutomorphicComparison (GLv)
open LocalHarmonicAnalysis.FlathNumberField (ArchimedeanCompletionProduct AdeleRingProduct φK adelicMatrixHom₂ jG)
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (χK IsNondegenerateAdeleCharacter IsArchimedeanUnitriangular genericUnipotentCharacter psi)
section
variable {K : Type} [Field K] [NumberField K] {n m : ℕ}
def IsLocalFactorData (π : Cusp K (Fin n)) (π' : Cusp K (Fin m)) (P Pd : Pl K → Polynomial ℂ) (ε : Pl K → ℂ → ℂ) : Prop :=
  ∀ v, AutomorphicRepresentationsGL.HasPairLAndEpsilonFactors (π.loc v) (π'.loc v) (psi v) (P v) (Pd v) (ε v)
def LfK (P : Pl K → Polynomial ℂ) (Q f : ℂ → ℂ) : Prop := ∃ x₀ : ℝ, ∀ s : ℂ, x₀ < s.re → ∃ a,
  HasProd (fun v => ((P v).eval ((SymplecticTransfer.qv v : ℂ) ^ (-s)))⁻¹) a ∧ f s = Q s * a
def IsTwistedConjugate (π : Cusp K (Fin n)) (π' : Cusp K (Fin n)) (t : ℝ) : Prop :=
  ∀ φ, φ ∈ π'.1 ↔ (fun g => conj (φ g * (ad g : ℂ) ^ (t * Complex.I))) ∈ π.1
def IsPoleCancellingFactor (π : Cusp K (Fin n)) (π' : Cusp K (Fin n)) (Q : ℂ → ℂ) : Prop :=
  ((∀ t, ¬ IsTwistedConjugate π π' t) ∧ Q = 1) ∨ ∃ t : ℝ, IsTwistedConjugate π π' t ∧ Q = fun s => s - 1 - t * Complex.I
def AdmΦ (Φ : ∀ v : Pl K, (Fin n → AdelicSymplecticBasics.Fv K v) → ℂ) : Prop :=
  (∀ v, Φ v ∈ SymplecticTransfer.SchwartzBruhatSpace n v) ∧ ∀ᶠ v in cofinite, Φ v = SymplecticTransfer.integralVectorIndicator n v
def HasPolynomiallyBoundedContinuation (x y δ : ℝ) (Q : ℂ → ℂ) (Ψ : ℝ → ℂ → ℂ) (Z : Pl K → ℂ → ℂ) : Prop := ∃ (I : ℝ → ℂ → ℂ) (x₀ C : ℝ) (N : ℕ),
  (∀ t, Differentiable ℂ (I t)) ∧ (∀ s : ℂ, x ≤ s.re → s.re ≤ y → ‖I s.im s‖ ≤ C * (1 + |s.im|) ^ N) ∧
  ∀ s : ℂ, x₀ < s.re → ∃ a, HasProd (fun v => Z v s) a ∧ ∀ t, I t s = Q s * Ψ t s * a
def Low (x y δ : ℝ) (Ψ : ℝ → ℂ → ℂ) : Prop := 0 < δ ∧ (∀ t, Differentiable ℂ (Ψ t)) ∧
  ∀ s : ℂ, x ≤ s.re → s.re ≤ y → δ ≤ ‖Ψ s.im s‖
def HasDualCommonContinuation (Q Ψ Ψd : ℂ → ℂ) (Z Zd : Pl K → ℂ → ℂ) : Prop := ∃ (I : ℂ → ℂ) (x₀ : ℝ), Differentiable ℂ I ∧
  ∀ s : ℂ, x₀ < s.re → (∀ a, HasProd (fun v => Z v s) a → I s = Q s * Ψ s * a) ∧
    ∃ a, HasProd (fun v => Zd v s) a ∧ I (1 - s) = Q (1 - s) * Ψd s * a
def EqualRankIntegral₂ (μ : Measure (G K n)) (DP : Set (G K n)) (φ φ' : G K n → ℂ) (Φ : AdelicRowVector K (Fin n) → ℂ) (s : ℂ) : ℂ :=
  ∫ g in DP, φ g * φ' g * (Φ (lr g) * (ad g : ℂ) ^ s) ∂μ
end
def CrudeSatakeBound : Prop := ∀ (K : Type) [Field K] [NumberField K] (n : ℕ) (π : Cusp K (Fin n)), π.Unitary →
  ∃ C : ℝ, ∀ v α, HeckeM (π.loc v) α → ∀ i, ‖α i‖ ≤ SymplecticTransfer.qv v ^ C ∧ ‖(α i)⁻¹‖ ≤ SymplecticTransfer.qv v ^ C
def DirLt : Prop := ∀ (K : Type) [Field K] [NumberField K] (n m : ℕ) (π : Cusp K (Fin m)) (π' : Cusp K (Fin n)) (x y : ℝ),
  0 < n → n < m → π.Unitary → π'.Unitary → ∃ δ Ψ, Low x y δ Ψ ∧ ∀ W W', Adm true π W → Adm false π' W' →
    HasPolynomiallyBoundedContinuation x y δ 1 Ψ fun v => PsiJ (psi v) 0 (W v) (W' v)
def DualLt : Prop := ∀ (K : Type) [Field K] [NumberField K] (n m : ℕ) (π : Cusp K (Fin m)) (π' : Cusp K (Fin n)),
  0 < n → n < m → π.Unitary → π'.Unitary → ∃ Ψ Ψd : ℂ → ℂ, Differentiable ℂ Ψd ∧ Ψd ≠ 0 ∧
    ∀ π₁ π₁', π₁.Unitary → π₁'.Unitary → SameInf π π₁ → SameInf π' π₁' → ∀ W W', Adm true π₁ W → Adm false π₁' W' →
      HasDualCommonContinuation 1 Ψ Ψd (fun v => PsiJ (psi v) 0 (W v) (W' v))
        fun v => PsiJ (psi v) (m - n - 1) (SymplecticTransfer.rt (partialLongWeylElement₂ m n v) (tilde (W v))) (tilde (W' v))
def DirEq : Prop := ∀ (K : Type) [Field K] [NumberField K] (n : ℕ) (π π' : Cusp K (Fin n)) (x y : ℝ) Q,
  0 < n → π.Unitary → π'.Unitary → IsPoleCancellingFactor π π' Q → ∃ δ Ψ, Low x y δ Ψ ∧ ∀ W W' Φ, Adm true π W → Adm false π' W' → AdmΦ Φ →
    HasPolynomiallyBoundedContinuation x y δ Q Ψ fun v => PsiE (W v) (W' v) (Φ v)
def DualEq : Prop := ∀ (K : Type) [Field K] [NumberField K] (n : ℕ) (π π' : Cusp K (Fin n)),
  0 < n → π.Unitary → π'.Unitary → ∃ Ψ Ψd : ℂ → ℂ, Differentiable ℂ Ψd ∧ Ψd ≠ 0 ∧
    ∀ π₁ π₁', π₁.Unitary → π₁'.Unitary → SameInf π π₁ → SameInf π' π₁' → ∃ t : ℝ, ∀ W W' Φ, Adm true π₁ W → Adm false π₁' W' →
      AdmΦ Φ → HasDualCommonContinuation (fun s => (s - 1 - t * Complex.I) * (s - t * Complex.I)) Ψ Ψd (fun v => PsiE (W v) (W' v) (Φ v))
        fun v => PsiE (tilde (W v)) (tilde (W' v)) (hat (psi v) (Φ v))
def ConjugateRankinSelbergEntire : Prop := ∀ (K : Type) [Field K] [NumberField K] (n m : ℕ) (π : Cusp K (Fin n)) (π' : Cusp K (Fin m)) P Pd ε, 0 < n →
  0 < m → π.Unitary → π'.Unitary → IsLocalFactorData π π' P Pd ε → (n ≠ m → ∃ f, Differentiable ℂ f ∧ Poly f ∧ LfK P 1 f) ∧
  ∀ (h : m = n) Q, IsPoleCancellingFactor π (h ▸ π') Q → ∃ f, Differentiable ℂ f ∧ Poly f ∧ LfK P Q f
def EqualRankFunctionalEquation₃ : Prop := ∀ (K : Type) [Field K] [NumberField K] (n : ℕ) (μ : Measure (G K n)) DP (μ₁ : Measure (G1 K (Fin n))) D₁
  (U : Subgroup (GF K n)) (L : ℕ) (x y : ℝ), 0 < n → μ.IsHaarMeasure → IsRationalFundamentalDomain (n - 1) μ DP → μ₁.IsHaarMeasure →
  SymplecticTransfer.IsSubgroupFundamentalDomain (Γ1 K (Fin n)) D₁ μ₁ → IsOpen (U : Set (GF K n)) → 0 < L → ∃ (c : ℝ) (k : ℕ) (C : ℝ), 0 < c ∧
  ∀ φ φ' B B' Φ A (z : ℂ), IsSmoothBoundedCuspidal φ → Fix U φ → RightDerivativesBounded₂ k B φ → IsSmoothBoundedCuspidal φ' → RightDerivativesBounded₂ 0 B' φ' → RapidDecayWithFourier Φ → Bd L k A Φ → Bd L k A (FT Φ) → z.re = 0 →
    (∀ (τ : ℝ) g, φ (scA (aI τ) * g) * φ' (scA (aI τ) * g) = Complex.exp (z * τ) * (φ g * φ' g)) →
    ∃ E : ℂ → ℂ, Differentiable ℂ E ∧ (∀ s : ℂ, x ≤ s.re → s.re ≤ y → ‖E s‖ ≤ C * B * B' * A) ∧
      let R := c * ∫ g in D₁, φ g.1 * φ' g.1 ∂μ₁
      ‖R‖ ≤ C * B * B' ∧ ∀ s : ℂ,
      (1 < s.re → IntegrableOn (fun g => φ g * φ' g * (Φ (lr g) * (ad g : ℂ) ^ s)) DP μ ∧ EqualRankIntegral₂ μ DP φ φ' Φ s =
        E s + R * (FT Φ 0 / (nd K (Fin n) * (s - 1) + z) - Φ 0 / (nd K (Fin n) * s + z))) ∧
      (s.re < 0 → EqualRankIntegral₂ μ DP (ti φ) (ti φ') (FT Φ) (1 - s) =
        E s + R * (FT Φ 0 / (nd K (Fin n) * (s - 1) + z) - Φ 0 / (nd K (Fin n) * s + z)))
def KirillovKernelEqualRank : Prop := ∀ (K : Type) [Field K] [NumberField K] (n : ℕ) (b : Bool), 0 < n → ∀ Ω ∈ 𝓝 (1 : ArchimedeanGL₃ K n),
  ∃ (f : ArchimedeanGL₃ K n → ℂ) (T : ℝ → ArchimedeanRowVector K (Fin n) → Op K n) (a : ArchimedeanRowVector K (Fin n) → SchwartzMap (ArchimedeanRowVector K (Fin n)) ℂ),
    Continuous f ∧ f 1 = 1 ∧ (∀ u, IsArchimedeanUnitriangular u → ∀ h, f (u * h) = cb b u * f h) ∧
    (∀ h, f h ≠ 0 → ∃ u, IsArchimedeanUnitriangular u ∧ ∃ ρ ∈ Ω, h = u * ρ ∧ 0 ≤ f ρ) ∧ (∀ t y, GoodOp (T t y)) ∧ (∀ y, a y 0 = 0) ∧
    (Continuous fun p : ArchimedeanRowVector K (Fin n) × ArchimedeanRowVector K (Fin n) => a p.1 p.2) ∧
    (∀ k l, ∃ (C : ℝ) (N : ℕ), ∀ y, SchwartzMap.seminorm ℝ k l (a y) ≤ C * (1 + ‖y‖) ^ N) ∧
    (∀ t φ, IsSmoothBoundedCuspidal φ → (Continuous fun p : ArchimedeanRowVector K (Fin n) × G K n => lift (T t p.1) φ p.2) ∧ ∀ h r,
      PartialWhittakerCoefficient (χb K b) 1 (fun g => ∫ y, lift (T t y) φ g * a y (inf (lr g)) ∂μI K (Fin n)) (h, r) =
        f h * (adI h : ℂ) ^ (-(t * Complex.I)) * PartialWhittakerCoefficient (χb K b) 1 φ (1, r)) ∧
    ∀ k M : ℕ, ∃ (k' N : ℕ) (C : ℝ), ∀ t y φ B, IsSmoothBoundedCuspidal φ → RightDerivativesBounded₂ k' B φ →
      RightDerivativesBounded₂ k (C * (1 + |t|) ^ N * (1 + ‖y‖) ^ (-(M : ℝ)) * B) (lift (T t y) φ)
end RankinSelbergTheory
end
end
section
open NumberField Matrix MeasureTheory Filter Topology Set
open scoped Classical Matrix.Norms.Operator ComplexConjugate ComplexOrder ENNReal
noncomputable section
namespace RankinSelbergTheory
open AutomorphicRepresentationsGL
open AutomorphicComparison (GLv)
open LocalHarmonicAnalysis.FlathNumberField (ArchimedeanCompletionProduct AdeleRingProduct φK adelicMatrixHom₂ jG)
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (χK IsNondegenerateAdeleCharacter IsArchimedeanUnitriangular genericUnipotentCharacter psi)
def KirillovDualProductForm : Prop := ∀ (K : Type) [Field K] [NumberField K] (n j : ℕ) (b : Bool), ∀ Ω ∈ 𝓝 (1 : ArchimedeanGL₃ K n),
  ∃ (f : ArchimedeanGL₃ K n → ℂ) (Θ : (Fin j → Fin n → ArchimedeanCompletionProduct K) → ℝ) (T : Op K (n + 1 + j)), Continuous f ∧ f 1 = 1 ∧
    (∀ u, IsArchimedeanUnitriangular u → ∀ h, f (u * h) = cb b u * f h) ∧ (∀ h, f h ≠ 0 → ∃ u, IsArchimedeanUnitriangular u ∧ ∃ ρ ∈ Ω, h = u * ρ ∧ 0 ≤ f ρ) ∧
    Continuous Θ ∧ HasCompactSupport Θ ∧ (∀ x, 0 ≤ Θ x) ∧ Θ 0 = 1 ∧ GoodOp T ∧
    ∀ φ, IsSmoothBoundedCuspidal φ → ∀ h x a, PartialWhittakerCoefficient (χb K b) 1 (lift T φ) (archimedeanBlockElement _ h x, a) = f h * Θ x * PartialWhittakerCoefficient (χb K b) 1 φ (1, a)
def IsUnfoldable {K : Type} [Field K] [NumberField K] {n : ℕ} (m : ℕ) (b : Bool) (φ' : G K n → ℂ) : Prop :=
  ∀ (hnm : n < m) (μ : Measure (G K n)) D DN, μ.IsHaarMeasure → IsRationalFundamentalDomain n μ D → IsRationalFundamentalDomain 0 μ DN → ∀ φ, IsSmoothBoundedCuspidal φ → ∃ x₀ : ℝ, ∀ s : ℂ, x₀ < s.re →
    IntegrableOn (fun h => PartialWhittakerCoefficient (χb K b) 1 φ (em hnm.le h) * PartialWhittakerCoefficient (χb K !b) 1 φ' h * (ad h : ℂ) ^ (s - ((m : ℂ) - n) / 2)) DN μ ∧
    GlobalRankinSelbergIntegral₂ hnm.le (χb K b) μ D φ φ' s =
      ∫ h in DN, PartialWhittakerCoefficient (χb K b) 1 φ (em hnm.le h) * PartialWhittakerCoefficient (χb K !b) 1 φ' h * (ad h : ℂ) ^ (s - ((m : ℂ) - n) / 2) ∂μ
structure Aut' {K : Type} [Field K] [NumberField K] {n : ℕ} (m : ℕ) (φ' : G K n → ℂ) (w' : ArchimedeanGL₃ K n → ℂ)
    (W' : ∀ v : Pl K, GLv (Fin n) v → ℂ) : Prop where
  au : Au φ'
  mg : ∃ r B, HasModerateGrowth₃ r B φ'
  u1 : IsUnfoldable m true φ'
  u2 : IsUnfoldable m false (ti φ')
  wk : PartialWhittakerCoefficient (χb K false) 1 φ' = pW w' W'
  wt : ∀ g, PartialWhittakerCoefficient (χb K true) 1 (ti φ') g = PartialWhittakerCoefficient (χb K false) 1 φ' (rationalToAdelicGL₄ K _ (SymplecticTransfer.Jn n K) * iT g)
  ae : AeS W'
  cont : ∀ v, Continuous (W' v)
  eqv : ∀ v u, SymplecticTransfer.UniT u → ∀ g, W' v (u * g) = ((psi v)⁻¹ (SymplecticTransfer.supA u.val) : ℂ) * W' v g
def GenDual : Prop := ∀ (K : Type) [Field K] [NumberField K] (n m : ℕ) (π : Cusp K (Fin m)) (w' : ArchimedeanGL₃ K n → ℂ),
  0 < n → n < m → π.Unitary → Continuous w' → (∀ u, IsArchimedeanUnitriangular u → ∀ g, w' (u * g) = cb false u * w' g) →
  w' (rationalToAdelicGL₄ K _ (SymplecticTransfer.Jn n K)).1 ≠ 0 → ∃ Ψ Ψd : ℂ → ℂ, Differentiable ℂ Ψd ∧ Ψd ≠ 0 ∧
    ∀ π₁, π₁.Unitary → SameInf π π₁ → ∀ W φ' W', Adm true π₁ W → Aut' m φ' w' W' →
      HasDualCommonContinuation 1 Ψ Ψd (fun v => PsiJ (psi v) 0 (W v) (W' v))
        fun v => PsiJ (psi v) (m - n - 1) (SymplecticTransfer.rt (partialLongWeylElement₂ m n v) (tilde (W v))) (tilde (W' v))
end RankinSelbergTheory
end
end
section
open NumberField Matrix MeasureTheory Filter Topology Set
open scoped Classical Matrix.Norms.Operator ComplexConjugate ComplexOrder ENNReal
noncomputable section
namespace RankinSelbergTheory
open AutomorphicRepresentationsGL
open AutomorphicComparison (GLv)
open LocalHarmonicAnalysis.FlathNumberField (ArchimedeanCompletionProduct AdeleRingProduct φK adelicMatrixHom₂ jG)
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (χK IsNondegenerateAdeleCharacter IsArchimedeanUnitriangular genericUnipotentCharacter psi)
def ScaledBesselK (μ : ℂ) (y : ℝ) : ℂ := ∫ r in Ioi (0 : ℝ), (Real.exp (-(2 * Real.pi * y * (r + r⁻¹))) : ℂ) * (r : ℂ) ^ (μ - 1)
section
variable {K : Type} [Field K] [NumberField K] {n m : ℕ}
def opAt (v : CP K) (T : (GL (Fin n) ℂ → ℂ) → GL (Fin n) ℂ → ℂ) : Op K n :=
  fun F g => T (fun y => F (g.1, Function.update g.2 v y)) (g.2 v)
def c1 (b : Bool) (u : GL (Fin n) ℂ) : ℂ := Complex.exp ((if b then 1 else -1) * (2 * Real.pi * Complex.I * (2 * (SymplecticTransfer.supA u.val).re)))
end
def FactorizableArchWhittaker₂ : Prop := ∀ (K : Type) [Field K] [NumberField K] [IsTotallyComplex K] (n : ℕ) (π : Cusp K (Fin n)) (b : Bool), 0 < n →
  π.Unitary → ∃ w : CP K → GL (Fin n) ℂ → ℂ, (∀ v, Continuous (w v) ∧ w v 1 = 1 ∧
    ∀ u, SymplecticTransfer.UniT u → ∀ g, w v (u * g) = c1 b u * w v g) ∧ Fac b π fun g => ∏ v, w v (g.2 v)
def KirillovOneComplexPlace : Prop := ∀ (K : Type) [Field K] [NumberField K] (n j : ℕ) (b : Bool) (v : CP K), ∀ Ω ∈ 𝓝 (1 : GL (Fin n) ℂ),
  ∃ (f : GL (Fin n) ℂ → ℂ) (Θ : (Fin j → Fin n → ℂ) → ℝ) (T : (GL (Fin (n + 1 + j)) ℂ → ℂ) → GL (Fin (n + 1 + j)) ℂ → ℂ),
    Continuous f ∧ f 1 = 1 ∧ (∀ u, SymplecticTransfer.UniT u → ∀ h, f (u * h) = c1 b u * f h) ∧
    (∀ h, f h ≠ 0 → ∃ u, SymplecticTransfer.UniT u ∧ ∃ ρ ∈ Ω, h = u * ρ ∧ 0 ≤ f ρ) ∧
    Continuous Θ ∧ HasCompactSupport Θ ∧ (∀ x, 0 ≤ Θ x) ∧ Θ 0 = 1 ∧ GoodOp (opAt (K := K) v T) ∧
    ∀ φ, IsSmoothBoundedCuspidal φ → ∀ g : G K (n + 1 + j), g.1.2 v = 1 → ∀ h x,
      PartialWhittakerCoefficient (χb K b) 1 (lift (opAt v T) φ) (g * jC v (bl _ h x)) = f h * Θ x * PartialWhittakerCoefficient (χb K b) 1 φ g
def WhittakerColumnStepAtComplexPlace : Prop := ∀ (K : Type) [Field K] [NumberField K] (k m : ℕ) (hk : k < m) (b : Bool) (v : CP K)
  (Φ : (Fin k → ℂ) → ℂ) (s : (Fin k → ℂ) → Matrix (Fin k) (Fin k) ℂ), ContDiff ℝ (⊤ : ℕ∞) Φ → HasCompactSupport Φ →
  ContDiff ℝ (⊤ : ℕ∞) s → (∀ x ∈ tsupport Φ, (s x).det ≠ 0) →
  ∃ T : (GL (Fin m) ℂ → ℂ) → GL (Fin m) ℂ → ℂ, GoodOp (opAt (K := K) v T) ∧ ∀ φ, IsSmoothBoundedCuspidal φ → ∀ g : G K m, g.1.2 v = 1 →
    ∀ h : GL (Fin k) ℂ, PartialWhittakerCoefficient (χb K b) 1 (lift (opAt v T) φ) (g * jC v (LocalHarmonicAnalysis.MirabolicRankinSelberg.emb hk.le h)) = Φ (SymplecticTransfer.eA k ℂ ᵥ* h.val) *
      PartialWhittakerCoefficient (χb K b) 1 φ (g * jC v (LocalHarmonicAnalysis.MirabolicRankinSelberg.emb hk.le (h * (toGL (s (SymplecticTransfer.eA k ℂ ᵥ* h.val)))⁻¹)))
end RankinSelbergTheory
end
end
section
open NumberField Matrix MeasureTheory Filter Topology Set
open scoped Classical Matrix.Norms.Operator ComplexConjugate ComplexOrder ENNReal
noncomputable section
namespace RankinSelbergTheory
open AutomorphicRepresentationsGL
open AutomorphicComparison (GLv)
open LocalHarmonicAnalysis.FlathNumberField (ArchimedeanCompletionProduct AdeleRingProduct φK adelicMatrixHom₂ jG)
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (χK IsNondegenerateAdeleCharacter IsArchimedeanUnitriangular genericUnipotentCharacter psi)
def IsArchWhittakerOfType {K : Type} [Field K] [NumberField K] (e : ℕ) (u₁ u₂ : ℂ) (w : ArchimedeanGL₃ K 2 → ℂ) : Prop := Continuous w ∧
  ∀ (u t k : ArchimedeanGL₃ K 2) (x : RP K → Fin 2 → ℝ) (y : CP K → Fin 2 → ℝ), IsArchimedeanUnitriangular u → (∀ v i, 0 < x v i) → (∀ v i, 0 < y v i) →
  (∀ v, (t.1 v).val = diagonal (x v)) → (∀ v, (t.2 v).val = diagonal fun i => (y v i : ℂ)) →
  (∀ v, k.1 v ∈ UnitaryMaximalCompact ℝ (Fin 2)) → (∀ v, k.2 v ∈ UnitaryMaximalCompact ℂ (Fin 2)) → w (u * t * k) = cb false u *
    (∏ v, (((k.1 v).val.det : ℝ) : ℂ) ^ e * ((x v 0 / x v 1 : ℝ) : ℂ) ^ (1 / 2 : ℂ) * ((x v 0 * x v 1 : ℝ) : ℂ) ^ ((u₁ + u₂) / 2) *
      ScaledBesselK ((u₁ - u₂) / 2) (x v 0 / x v 1 / 2)) *
    ∏ v, ((y v 0 / y v 1 : ℝ) : ℂ) * ((y v 0 * y v 1 : ℝ) : ℂ) ^ (u₁ + u₂) * ScaledBesselK (u₁ - u₂) (y v 0 / y v 1)
end RankinSelbergTheory
end
end
section
open NumberField Matrix MeasureTheory Filter Topology Set
open scoped Classical Matrix.Norms.Operator ComplexConjugate ComplexOrder ENNReal
noncomputable section
namespace RankinSelbergTheory
namespace EqualRankIntegral
open AutomorphicRepresentationsGL
def EqualRankIntegrandBound : Prop := ∀ (K : Type) [Field K] [NumberField K] (n : ℕ) (μ : Measure (G K n)) DP
  (U : Subgroup (GF K n)) (L : ℕ) (x y : ℝ), 0 < n → μ.IsHaarMeasure → IsRationalFundamentalDomain (n - 1) μ DP →
  IsOpen (U : Set (GF K n)) → 0 < L → 1 < x → ∃ (k : ℕ) (C : ℝ),
  ∀ φ φ' B B' (Φ : AdelicRowVector K (Fin n) → ℂ) A (z : ℂ), IsSmoothBoundedCuspidal φ → Fix U φ → RightDerivativesBounded₂ k B φ → IsSmoothBoundedCuspidal φ' → RightDerivativesBounded₂ 0 B' φ' → Bd L k A Φ → z.re = 0 →
    (∀ (τ : ℝ) g, φ (scA (aI τ) * g) * φ' (scA (aI τ) * g) = Complex.exp (z * τ) * (φ g * φ' g)) →
    ∀ σ : ℝ, x ≤ σ → σ ≤ y →
      ∫⁻ g in DP, ‖φ g * φ' g‖ₑ * ‖Φ (lr g)‖ₑ * ENNReal.ofReal (ad g ^ σ) ∂μ ≤ ENNReal.ofReal (C * B * B' * A)
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
def PhF (Φ : ∀ v : Pl K, (Fin n → AdelicSymplecticBasics.Fv K v) → ℂ) (x : Fin n → FiniteAdeles₄ K) : ℂ := ∏ᶠ v, Φ v fun i => ev v (x i)
structure IsBoundedLatticeSupported (b : (Fin n → FiniteAdeles₄ K) → ℂ) (L : ℕ) (M : ℝ) : Prop where
  cont : Continuous b
  bd : ∀ x, ‖b x‖ ≤ M
  lev : ∀ x, b x ≠ 0 → ∀ i, (L : FiniteAdeles₄ K) * x i ∈ IntegralFiniteAdeles₃ K
end EqualRankIntegral
end RankinSelbergTheory
end
end
section
open NumberField Matrix MeasureTheory Filter Topology Set
noncomputable section
namespace RankinSelbergTheory.ArchimedeanUnfolding₂
open Real
def gam (μ ρ : ℝ) : ℝ := exp (-(2 * π * ρ)) * ρ ^ (μ - 1)
def GammaWeightedTransform (μ : ℝ) (h : ℝ → ℝ) (ε : ℝ) : ℝ := ∫ ρ in Ioi (0 : ℝ), gam μ ρ * h (2 * π * ε / ρ)
def HS : Submodule ℝ (ℝ → ℝ) := Submodule.span ℝ {h | ∃ l > (0 : ℝ), h = fun τ => exp (-(l * τ))}
variable {μ a : ℝ} {h g : ℝ → ℝ} {L : ℕ}
end RankinSelbergTheory.ArchimedeanUnfolding₂
end
end
section
open MeasureTheory Set Filter Topology
noncomputable section
namespace RankinSelbergTheory.SignTwist₂
def gR (ν : ℂ) (y : ℝ) : ℂ := (Real.sqrt y : ℂ) * ScaledBesselK ν (y / 2)
end RankinSelbergTheory.SignTwist₂
end
end
section
open NumberField Matrix MeasureTheory Filter Topology Set
open scoped ComplexConjugate InnerProductSpace Matrix.Norms.Operator
noncomputable section
namespace RankinSelbergTheory.WhittakerModels
open SymplecticTransfer LocalHarmonicAnalysis LocalHarmonicAnalysis.StrongMultiplicityOne₂
variable {n : ℕ}
def glV (n : ℕ) : IntertwinerWhittakerLemmas.LG (GL (Fin n) ℂ) (Matrix (Fin n) (Fin n) ℂ) where
  r := Units.coeHom _
  emb := NumberFieldFlath.val_emb
  g := ⊤
  ex X t := (Matrix.isUnit_exp (t • X.1)).unit
  r_ex X t := rfl
  ad _ _ _ := trivial
theorem duW (b : Bool) (W W' : Type) [Fintype W] [Fintype W'] (E : URep (ArchimedeanGL₂ W W' n)) {Λ Λ'}
    (h : IsWhittakerFunctionalForm IsArchimedeanUnitriangular (fun u => if b then genericUnipotentCharacter u else conj (genericUnipotentCharacter u)) E Λ)
    (h' : IsWhittakerFunctionalForm IsArchimedeanUnitriangular (fun u => if b then genericUnipotentCharacter u else conj (genericUnipotentCharacter u)) E Λ') {a0 x0}
    (t : (glL W W' n).Test a0) (h0 : Λ (fun g => a0 ((glL W W' n).r g)) x0 ≠ 0) : ∃ c : ℂ, ∀ a, (glL W W' n).Test a →
      ∀ x, Λ' (fun g => a ((glL W W' n).r g)) x = c * Λ (fun g => a ((glL W W' n).r g)) x := by
  cases b
  swap
  · exact StrongMultiplicityOne₂.du StrongMultiplicityOne₂.uq _ _ n E Λ Λ' h h' a0 x0 t h0
  let d : ArchimedeanGL₂ W W' n := (fun _ => dSign n ℝ, fun _ => dSign n ℂ)
  have k : ∀ u : ArchimedeanGL₂ W W' n, IsArchimedeanUnitriangular u → IsArchimedeanUnitriangular (d⁻¹⁻¹ * u * d⁻¹) ∧
      (if false = true then genericUnipotentCharacter (d⁻¹⁻¹ * u * d⁻¹) else conj (genericUnipotentCharacter (d⁻¹⁻¹ * u * d⁻¹))) = genericUnipotentCharacter u := fun u hu => by
    rw [inv_inv]
    refine ⟨⟨fun w => (hu.1 w).conj_diagonalGL _, fun w => (hu.2 w).conj_diagonalGL _⟩, ?_⟩
    have e1 : ∀ w, supA ((d * u * d⁻¹).1 w).val = -supA (u.1 w).val := fun w => superdiagonalSum_signDiagonal_conj _
    have e2 : ∀ w, supA ((d * u * d⁻¹).2 w).val = -supA (u.2 w).val := fun w => superdiagonalSum_signDiagonal_conj _
    simp only [genericUnipotentCharacter, e1, e2, Bool.false_eq_true, if_false, Complex.neg_re, mul_neg, Finset.sum_neg_distrib, ← neg_add,
      Circle.exp_neg, Circle.coe_inv_eq_conj, Complex.conj_conj]
  have e : ∀ (a : ArchimedeanMatrixAlgebra W W' n → ℂ) g, a ((glL W W' n).r d * (glL W W' n).r (d⁻¹ * g)) = a ((glL W W' n).r g) := fun a g => by
    rw [← map_mul, mul_inv_cancel_left]
  obtain ⟨c, hc⟩ := StrongMultiplicityOne₂.du StrongMultiplicityOne₂.uq _ _ n E _ _ (whittakerFunctional_conj h _ k) (whittakerFunctional_conj h' _ k) _ x0 (test_l t d)
    (fun z => h0 ((congrArg (Λ · x0) (funext (e a0))).symm.trans z))
  refine ⟨c, fun a ta x => ?_⟩
  have := hc _ (test_l ta d) x
  rwa [show (fun g => a ((glL W W' n).r d * (glL W W' n).r (d⁻¹ * g))) = _ from funext (e a)] at this
def qV (n : ℕ) : ArchimedeanGL₂ Empty Unit n ≃ₜ* GL (Fin n) ℂ where
  toFun g := g.2 ()
  invFun h := (isEmptyElim, fun _ => h)
  left_inv g := Prod.ext (funext fun w => isEmptyElim w) rfl
  right_inv h := rfl
  map_mul' _ _ := rfl
  continuous_toFun := (continuous_apply ()).comp continuous_snd
  continuous_invFun := continuous_const.prodMk (continuous_pi fun _ => continuous_id)
theorem compactSupport_comp_homeomorph {G G' : Type} [TopologicalSpace G] [TopologicalSpace G'] {a : G' → ℂ} (h : Cc a) (e : G ≃ₜ G') :
    Cc fun g => a (e g) := ⟨h.1.comp e.continuous, h.2.comp_homeomorph e⟩
theorem wf_iso {G G' : Type} [Group G] [TopologicalSpace G] [Group G'] [TopologicalSpace G'] (q : G' ≃ₜ* G)
    {N : G → Prop} {χ : G → ℂ} {E : URep G} {Λ} (h : IsWhittakerFunctionalForm N χ E Λ) :
    IsWhittakerFunctionalForm (fun u => N (q u)) (fun u => χ (q u)) (unitaryPullback E q.toMonoidHom q.continuous q.surjective)
      fun f x => Λ (fun g => f (q.symm g)) x where
  add a b ha hb x := h.add _ _ (compactSupport_comp_homeomorph ha q.symm.toHomeomorph) (compactSupport_comp_homeomorph hb q.symm.toHomeomorph) x
  smul c a ha x := h.smul c _ (compactSupport_comp_homeomorph ha q.symm.toHomeomorph) x
  add' a ha := h.add' _ (compactSupport_comp_homeomorph ha q.symm.toHomeomorph)
  smul' a ha := h.smul' _ (compactSupport_comp_homeomorph ha q.symm.toHomeomorph)
  bd K hK := (h.bd _ (hK.image q.continuous)).imp fun C hC a ha hs M hM =>
    hC _ (compactSupport_comp_homeomorph ha q.symm.toHomeomorph) (fun g e => ⟨_, hs _ e, q.apply_symm_apply g⟩) M fun g => hM _
  right a ha k x := by
    have := h.right _ (compactSupport_comp_homeomorph ha q.symm.toHomeomorph) (q k) x
    have e1 : (fun g => a (q.symm.toHomeomorph (g * q k))) = fun g => a (q.symm g * k) := funext fun g => by
      show a (q.symm (g * q k)) = _; rw [map_mul, q.symm_apply_apply]
    show Λ (fun g => a (q.symm g * k)) x = Λ (fun g => a (q.symm g)) (E.ρ (q k⁻¹) x)
    rw [map_inv, ← e1]; exact this
  left a ha u hu x := by
    have := h.left _ (compactSupport_comp_homeomorph ha q.symm.toHomeomorph) (q u) hu x
    have e1 : (fun g => a (q.symm.toHomeomorph ((q u)⁻¹ * g))) = fun g => a (u⁻¹ * q.symm g) := funext fun g => by
      show a (q.symm ((q u)⁻¹ * g)) = _; rw [map_mul, map_inv, q.symm_apply_apply]
    show Λ (fun g => a (u⁻¹ * q.symm g)) x = χ (q u) * Λ (fun g => a (q.symm g)) x
    rw [← e1]; exact this
theorem c1_eq (b : Bool) (u : ArchimedeanGL₂ Empty Unit n) :
    (if b then genericUnipotentCharacter u else conj (genericUnipotentCharacter u)) = c1 b (u.2 ()) := by
  have : (genericUnipotentCharacter u : ℂ) = Complex.exp ((2 * Real.pi * (2 * (supA (u.2 ()).val).re) : ℝ) * Complex.I) := by
    simp [genericUnipotentCharacter, Circle.coe_exp]
  cases b
  · simp only [Bool.false_eq_true, if_false, this, c1, ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I]
    congr 1; push_cast; ring
  · simp only [if_true, this, c1]; congr 1; push_cast; ring
theorem duV (b : Bool) (E : URep (GL (Fin n) ℂ)) {Λ Λ'} (h : IsWhittakerFunctionalForm UniT (c1 b) E Λ) (h' : IsWhittakerFunctionalForm UniT (c1 b) E Λ') {a0 x0}
    (t : (glV n).Test a0) (h0 : Λ (fun g => a0 g.val) x0 ≠ 0) : ∃ c : ℂ, ∀ a, (glV n).Test a →
      ∀ x, Λ' (fun g => a g.val) x = c * Λ (fun g => a g.val) x := by
  have k : ∀ {Λ}, IsWhittakerFunctionalForm UniT (c1 b) E Λ → IsWhittakerFunctionalForm IsArchimedeanUnitriangular (fun u => if b then genericUnipotentCharacter u else conj (genericUnipotentCharacter u))
      (unitaryPullback E (qV n).toMonoidHom (qV n).continuous (qV n).surjective) fun f x => Λ (fun g => f ((qV n).symm g)) x :=
    fun {Λ} h => by
    have := wf_iso (qV n) h
    convert this using 2
    · exact ⟨fun hu => hu.2 (), fun hu => ⟨fun w => isEmptyElim w, fun _ => hu⟩⟩
    · exact c1_eq b _
  have tt : ∀ {a}, (glV n).Test a → (glL Empty Unit n).Test fun M => a (M.2 ()) := fun {a} t =>
    ⟨t.1.comp ((contDiff_apply (𝕜 := ℝ) (E := Matrix (Fin n) (Fin n) ℂ) ()).comp contDiff_snd),
      t.2.comp_homeomorph (qV n).toHomeomorph⟩
  obtain ⟨c, hc⟩ := duW b Empty Unit _ (k h) (k h') (tt t) h0
  exact ⟨c, fun a ta x => hc _ (tt ta) x⟩
end RankinSelbergTheory.WhittakerModels
end
end
