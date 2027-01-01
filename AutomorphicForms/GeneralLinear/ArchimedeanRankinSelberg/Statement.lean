import AutomorphicForms.GeneralLinear.ArchimedeanWhittaker.Statement

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology SchwartzMap

noncomputable section
namespace GeneralLinearForms.ArchimedeanRankinSelberg
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker

section
variable {𝕜 : Type} [RCLike 𝕜] {i l n : ℕ} {H : Type} [Group H]
def hi (u : Fin i → Fin l → 𝕜) : GL (Fin (i + l)) 𝕜 :=
  ⟨reindex finSumFinEquiv finSumFinEquiv (fromBlocks 1 (of u) 0 1), reindex finSumFinEquiv finSumFinEquiv (fromBlocks 1 (-of u) 0 1),
    by simp [fromBlocks_multiply], by simp [fromBlocks_multiply]⟩
def lo (v : Fin l → Fin i → 𝕜) : GL (Fin (i + l)) 𝕜 :=
  ⟨reindex finSumFinEquiv finSumFinEquiv (fromBlocks 1 0 (of v) 1), reindex finSumFinEquiv finSumFinEquiv (fromBlocks 1 0 (-of v) 1),
    by simp [fromBlocks_multiply], by simp [fromBlocks_multiply]⟩
variable [MeasurableSpace 𝕜] (μ : Measure 𝕜)
def FEa (j : GL (Fin n) 𝕜 →* H) (kL kR : 𝕜ˣ → ℂ) (w : H → ℂ) (a : 𝕜ˣ) (Ψ : 𝓢(Mx n 𝕜, ℂ)) (g : H) : Prop :=
  GeneralLinearIntegral μ (fun x => Ψ x.val * w (g * j x) * kL (a * dt x) * (md (dt x).val ^ (((n : ℝ) - 1) / 2) : ℝ)) =
    GeneralLinearIntegral μ fun y => MatrixFourierTransform₂ μ Ψ y.val * w (g * j y⁻¹) * kR (a / dt y) * (md (dt y).val ^ (((n : ℝ) + 1) / 2) : ℝ)
end

def St_up : Prop := ∀ (𝕜 : Type) [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜] (μ : Measure 𝕜), IsSelfDualMeasure μ → ∀ (i l : ℕ) (L₁ L₂ : List CharacterEntry) (φ : GL (Fin (i + l)) 𝕜 → ℂ),
  LG (MonoidHom.id _) φ → (∀ u g, φ (hi u * g) = φ g) →
  (∀ m₂ g, GG μ (MonoidHom.id _) L₁ fun m₁ : GL (Fin i) 𝕜 => φ (bl m₁ m₂ * g) * mp m₁.val.det (-(l : ℂ) / 2)) →
  (∀ m₁ g, GG μ (MonoidHom.id _) L₂ fun m₂ : GL (Fin l) 𝕜 => φ (bl m₁ m₂ * g) * mp m₂.val.det ((i : ℂ) / 2)) →
  GG μ (MonoidHom.id _) (L₁ ++ L₂) φ
def PrincipalSeriesWeakEquation₂ : Prop := ∀ (𝕜 : Type) [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜] (μ : Measure 𝕜), IsSelfDualMeasure μ → ∀ (n : ℕ) (L : List CharacterEntry), L.length = n → ∀ f ∈ NormalisedPrincipalSeries (𝕜 := 𝕜) (n := n) L,
  GG μ (MonoidHom.id _) L f ∧ ∀ c : 𝕜, c ≠ 0 → GG μ (MonoidHom.id _) L (Wf μ c L f)
def WeakEquationPermTranslateInvariance : Prop := ∀ (𝕜 : Type) [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜] (μ : Measure 𝕜), IsSelfDualMeasure μ → ∀ (n : ℕ) (H : Type) [Group H] (j : GL (Fin n) 𝕜 →* H) (L : List CharacterEntry) (w : H → ℂ), GG μ j L w →
  (∀ L', L.Perm L' → GG μ j L' w) ∧ (∀ x₀, GG μ j L fun g => w (g * j x₀)) ∧ (∀ h, GG μ j L fun g => w (h * g)) ∧
  ∀ (δ : H →* 𝕜ˣ) (x : CharacterEntry), (∀ y, δ (j y) = dt y) → GG μ j (L.map (· + x)) fun g => w g * ch x (δ g)
def St_dn : Prop := ∀ (𝕜 : Type) [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜] (μ : Measure 𝕜), IsSelfDualMeasure μ → ∀ (l : ℕ) (x : CharacterEntry) (i : ℤ) (kL kR : 𝕜ˣ → ℂ) (F : GL (Fin (1 + l)) 𝕜 → ℂ), IsRapidDecayAtZeroAndInfinity kL → IsRapidDecayAtZeroAndInfinity kR →
  LG (MonoidHom.id _) F → (∀ u g, F (hi u * g) = F g) → (∀ (t : GL (Fin 1) 𝕜) g, F (bl t 1 * g) = ch x (dt t) * mp t.val.det ((l : ℂ) / 2) * F g) →
  FEk μ (MonoidHom.id _) kL kR F → ∀ g, FEk μ (MonoidHom.id _) (cvU μ kL fun t => rightFactorKernel (i + x.1) t / ch x t) (cvU μ kR fun t => leftFactorKernel (i + x.1) t / ch x t)
    fun h : GL (Fin l) 𝕜 => F (bl 1 h * g) * mp h.val.det (1 / 2)
def JacquetIntegralConvergenceBound : Prop := ∀ (𝕜 : Type) [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜] (μ : Measure 𝕜), μ.IsAddHaarMeasure → ∀ (n : ℕ) (L : List CharacterEntry), L.length = n → L.Pairwise (fun x y => y.2.re < x.2.re) →
  ∃ C : ℝ, ∀ f ∈ NormalisedPrincipalSeries (𝕜 := 𝕜) (n := n) L, ∀ B : ℝ, (∀ o, IsUnitaryGL o → ‖f o‖ ≤ B) →
    Integrable (fun x => f (wl n * nN x)) (Measure.pi fun _ => μ) ∧ ∫ x, ‖f (wl n * nN x)‖ ∂(Measure.pi fun _ => μ) ≤ C * B
def characterSignPow (𝕜 : Type) [RCLike 𝕜] (n : ℕ) (X : List CharacterEntry) : ℂ := ((X.map fun x => ch x (-1 : 𝕜ˣ)).prod) ^ (n - 1)
def St_P5 : Prop := ∀ (𝕜 : Type) [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜] (μ : Measure 𝕜), IsSelfDualMeasure μ → ∀ (n r : ℕ) (hr : r < n) (ν : Measure (GL (Fin r) 𝕜)), NuK ν → ∀ (β X : List CharacterEntry) (W : GL (Fin n) 𝕜 → ℂ),
  β.length = n → X.length = r → IsWhittakerTypeWithGauges 1 W → GG μ (MonoidHom.id _) β W → ∀ f ∈ NormalisedPrincipalSeries (𝕜 := 𝕜) (n := r) X, ∃ (E : ℂ → ℂ) (σ : ℝ), IsEntireBoundedInStrips E ∧ ∀ s : ℂ, σ < s.re →
    INi μ ν (archZetaIntegrand hr.le W (Wf μ (-1) X f) s) ∧ ze μ ν hr.le W (Wf μ (-1) X f) s * GaussianGammaProductLeft 𝕜 (entrySums β X) s = E s ∧
    (∀ x, Integrable (fun Y => W (sg n ^ r * hY x Y)) (muM μ r (n - r - 1))) ∧ INi μ ν (archDualZetaIntegrand μ W (Wf μ (-1) X f) (-s)) ∧
    zd μ ν W (Wf μ (-1) X f) (-s) * characterSignPow 𝕜 n X * GaussianGammaProductRight 𝕜 (entrySums β X) (-s) = E (-s)
def pr (x : ℤ × ℂ) : List CharacterEntry := [((x.1.natAbs : ℤ) + 1, x.2 - (x.1.natAbs : ℂ) / 2), (0, x.2 + (x.1.natAbs : ℂ) / 2)]
end GeneralLinearForms.ArchimedeanRankinSelberg
