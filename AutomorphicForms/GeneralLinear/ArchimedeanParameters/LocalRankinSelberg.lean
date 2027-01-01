import AutomorphicForms.GeneralLinear.ArchimedeanParameters.Defs
import AutomorphicForms.GeneralLinear.ArchimedeanRankinSelberg.Statement
import AutomorphicForms.GeneralLinear.ArchimedeanWhittakerIntegrals.MellinTransforms

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology SchwartzMap ContDiff

noncomputable section
namespace GeneralLinearForms.ArchimedeanParameters
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker

section
variable {𝕜 : Type} [RCLike 𝕜] {m n r : ℕ}
def eta (y : Fin (m + 1) → 𝕜) : GL (Fin (m + 1)) 𝕜 := gm fun a b => if a = Fin.last m then y b else if a = b then 1 else 0
def dualZetaInnerIntegrand (W : GL (Fin n) 𝕜 → ℂ) (W' : GL (Fin r) 𝕜 → ℂ) (s : ℂ) (Y : Fin r → Fin (n - r - 1) → 𝕜) (x : GL (Fin r) 𝕜) : ℂ :=
  W (sg n ^ r * hY x Y) * W' x * mp x.val.det (s - ((n : ℂ) - r) / 2)
variable [MeasurableSpace 𝕜] (μ : Measure 𝕜) (ν : Measure (GL (Fin r) 𝕜))
def zetaWithLastRowTest (h : r ≤ n) (W : GL (Fin n) 𝕜 → ℂ) (W' : GL (Fin r) 𝕜 → ℂ) (Φ : (Fin r → 𝕜) → ℂ) (s : ℂ) : ℂ := UnipotentQuotientIntegral₄ μ ν fun x => archZetaIntegrand h W W' s x * Φ (ArchimedeanWhittaker.lastRow₃ x)
structure Fam (hr : r < n) (T : Multiset CharacterEntry) (e : ℂ) (W : GL (Fin n) 𝕜 → ℂ) (W' : GL (Fin r) 𝕜 → ℂ) (σ : ℝ) (E : GL (Fin n) 𝕜 → GL (Fin r) 𝕜 → ℂ → ℂ) : Prop where
  cont : Continuous fun p : GL (Fin n) 𝕜 × GL (Fin r) 𝕜 × ℂ => E p.1 p.2.1 p.2.2
  bs : ∀ y z, IsEntireBoundedInStrips (E y z)
  grow : ∀ a b R : ℝ, ∃ (C : ℝ) (M : ℕ), ∀ y z (s : ℂ) (B : ℝ), 1 ≤ B → HasEntriesBoundedBy B y → HasEntriesBoundedBy R z → a ≤ s.re → s.re ≤ b → ‖E y z s‖ ≤ C * B ^ M
  majorantRight : ∀ (R : ℝ) (s : ℂ), σ < s.re → ∃ (G : GL (Fin r) 𝕜 × (Fin r → 𝕜) → ℝ) (M : ℕ), Integrable G (ν.prod (Measure.pi fun _ => μ)) ∧
    ∀ y z (B : ℝ), 1 ≤ B → HasEntriesBoundedBy B y → HasEntriesBoundedBy R z → ∀ p, IsUnitaryGL p.1 → ‖inI (archZetaIntegrand hr.le (fun g => W (g * y)) (fun g => W' (g * z)) s) p.1 p.2‖ ≤ B ^ M * G p
  eqR : ∀ y z (s : ℂ), σ < s.re → ze μ ν hr.le (fun g => W (g * y)) (fun g => W' (g * z)) s * GaussianGammaProductLeft 𝕜 T s = E y z s
  majorantLeft : ∀ (R : ℝ) (s : ℂ), s.re < -σ → ∃ (G : (GL (Fin r) 𝕜 × (Fin r → 𝕜)) × (Fin r → Fin (n - r - 1) → 𝕜) → ℝ) (M : ℕ),
    Integrable G ((ν.prod (Measure.pi fun _ => μ)).prod (muM μ r (n - r - 1))) ∧
    ∀ y z (B : ℝ), 1 ≤ B → HasEntriesBoundedBy B y → HasEntriesBoundedBy R z → ∀ p, IsUnitaryGL p.1.1 → ‖inI (dualZetaInnerIntegrand (fun g => W (g * y)) (fun g => W' (g * z)) s p.2) p.1.1 p.1.2‖ ≤ B ^ M * G p
  eqL : ∀ y z (s : ℂ), s.re < -σ → zd μ ν (fun g => W (g * y)) (fun g => W' (g * z)) s * e * GaussianGammaProductRight 𝕜 T s = E y z s
end

def St_van : Prop := ∀ (X : Type) [MeasurableSpace X] (l : Measure X) (w : X → ℂ) (K : X → ℂ → ℂ) (g : X → ℝ) (s₁ : ℂ) (j : ℕ), (∀ x, Differentiable ℂ (K x)) →
  Measurable (fun p : X × ℂ => K p.1 p.2) → Measurable w → (∀ x s, ‖s - s₁‖ ≤ 1 → ‖K x s‖ ≤ g x) → Integrable (fun x => ‖w x‖ * g x) l →
  (∀ x, (j : ℕ∞) < analyticOrderAt (K x) s₁) → (j : ℕ∞) < analyticOrderAt (fun s => ∫ x, w x * K x s ∂l) s₁
end GeneralLinearForms.ArchimedeanParameters
