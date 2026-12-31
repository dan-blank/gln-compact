import Functoriality.TensorProducts.JacquetIntegral.Defs
import Functoriality.SmallRank.RealGroups.ArchimedeanZetaIntegrals.Main
open NumberField Matrix MeasureTheory Filter Topology Set
open scoped Classical Matrix.Norms.Operator ComplexConjugate
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace FontaineMazurTheory.J.C
open AutomorphicRepresentationsGL RankinSelbergTheory ArchimedeanWhittakerTheory ArchimedeanWhittakerTheory.R UnitaryWhittaker.SectionKernelFamily
open LocalHarmonicAnalysis.NumberFieldFlath (ArchimedeanMaximalCompactGL)
variable {K : Type} [Field K] [NumberField K] {m : ℕ}
variable {e : RP K → Fin m → ℕ} {l : CP K → Fin m → ℤ} {k : RP K → Fin m → ℕ} {c : Par K m} {f f' : ArchimedeanGL₃ K m → ℂ}
section lim
variable {lN : Measure (ArchUnipotent K m)} [lN.IsHaarMeasure] {Θ J₀ Je : Par K m → ℂ} {c₁ : Par K m} {X X' V V' : Par K m → ArchimedeanGL₃ K m → ℂ}
  {L : ℂ → Par K m} {r : ℕ} {w w' : ArchimedeanGL₃ K m → ℂ}
def IsEntireJacquetContinuation (lN : Measure (ArchUnipotent K m)) (k : RP K → Fin m → ℕ) (Θ J₀ : Par K m → ℂ) (X V : Par K m → ArchimedeanGL₃ K m → ℂ) : Prop := (∀ g, Differentiable ℂ fun c' => V c' g) ∧
  ∀ c', bp k c' ∈ BlockParameterCone₂ (0 : RP K → Fin m → ℕ) → ∀ g, V c' g * J₀ (bp k c') = Θ (bp k c') * Jac lN (X c') g
theorem IsEntireJacquetContinuation.congr (h : IsEntireJacquetContinuation lN k Θ J₀ X V) (e1 : ∀ c' g, X' c' g = X c' g) : IsEntireJacquetContinuation lN k Θ J₀ X' V := by
  rwa [show X' = X from funext fun c' => funext (e1 c')]
theorem IsEntireJacquetContinuation.smul (h : IsEntireJacquetContinuation lN k Θ J₀ X V) {q : Par K m → ℂ} (hq : Differentiable ℂ q) :
    IsEntireJacquetContinuation lN k Θ J₀ (fun c' g => q c' * X c' g) fun c' g => q c' * V c' g :=
  ⟨fun g => hq.mul (h.1 g), fun c' hc g => by rw [ArchimedeanHeightBounds.jac_smul, mul_assoc, h.2 c' hc]; ring⟩
theorem jac_add {μ : Par K m} (hμ : μ ∈ BlockParameterCone₂ (0 : RP K → Fin m → ℕ)) (h : Sect e l μ f) (h' : Sect e l μ f') (g : ArchimedeanGL₃ K m) :
    Jac lN (fun x => f x + f' x) g = Jac lN f g + Jac lN f' g := by
  obtain ⟨_, _, a⟩ := jac_pol (lN := lN) UnitaryWhittaker.jac0_holds hμ h
  obtain ⟨_, _, b⟩ := jac_pol (lN := lN) UnitaryWhittaker.jac0_holds hμ h'
  have := ArchimedeanHeightBounds.jac_lin (lN := lN) (a g).1 (b g).1 1 (-1)
  simpa using this
theorem IsEntireJacquetContinuation.add (h : IsEntireJacquetContinuation lN k Θ J₀ X V) (h' : IsEntireJacquetContinuation lN k Θ J₀ X' V') (s : ∀ c', Sect e l (bp k c') (X c'))
    (s' : ∀ c', Sect e l (bp k c') (X' c')) : IsEntireJacquetContinuation lN k Θ J₀ (fun c' g => X c' g + X' c' g) fun c' g => V c' g + V' c' g :=
  ⟨fun g => (h.1 g).add (h'.1 g), fun c' hc g => by rw [jac_add hc (s c') (s' c'), add_mul, h.2 c' hc, h'.2 c' hc]; ring⟩
def IsJacquetTermOfOrder (lN : Measure (ArchUnipotent K m)) (k : RP K → Fin m → ℕ) (Θ J₀ : Par K m → ℂ) (L : ℂ → Par K m) (r : ℕ)
    (X : Par K m → ArchimedeanGL₃ K m → ℂ) (w : ArchimedeanGL₃ K m → ℂ) : Prop := ∃ (D : Par K m → ℂ) (V : Par K m → ArchimedeanGL₃ K m → ℂ),
  Differentiable ℂ D ∧ D (L 0) ≠ 0 ∧ IsEntireJacquetContinuation lN k Θ J₀ (fun c' g => D c' * X c' g) V ∧
  ∀ g, Tendsto (fun τ => V (L τ) g / (D (L τ) * τ ^ r)) (𝓝[≠] 0) (𝓝 (w g))
theorem ev_ne {D : Par K m → ℂ} (hL : Continuous L) (hD : Differentiable ℂ D) (h0 : D (L 0) ≠ 0) :
    ∀ᶠ τ in 𝓝[≠] (0 : ℂ), D (L τ) ≠ 0 ∧ τ ≠ 0 :=
  (((hD.continuous.comp hL).continuousAt.eventually_ne h0).filter_mono nhdsWithin_le_nhds).and self_mem_nhdsWithin
theorem IsJacquetTermOfOrder.congr (h : IsJacquetTermOfOrder lN k Θ J₀ L r X w) (e1 : ∀ c' g, X' c' g = X c' g) (e2 : ∀ g, w' g = w g) : IsJacquetTermOfOrder lN k Θ J₀ L r X' w' := by
  rwa [show X' = X from funext fun c' => funext (e1 c'), show w' = w from funext e2]
theorem IsJacquetTermOfOrder.smul (hL : Continuous L) (h : IsJacquetTermOfOrder lN k Θ J₀ L r X w) {q : Par K m → ℂ} (hq : Differentiable ℂ q) :
    IsJacquetTermOfOrder lN k Θ J₀ L r (fun c' g => q c' * X c' g) fun g => q (L 0) * w g := by
  obtain ⟨D, V, d, d0, p, t⟩ := h
  refine ⟨D, _, d, d0, (p.smul hq).congr fun c' g => by ring, fun g => ?_⟩
  have a : Tendsto (fun τ => q (L τ)) (𝓝[≠] 0) (𝓝 (q (L 0))) :=
    (hq.continuous.comp hL).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  exact (a.mul (t g)).congr fun τ => by ring
theorem IsJacquetTermOfOrder.add (hL : Continuous L) (h : IsJacquetTermOfOrder lN k Θ J₀ L r X w) (h' : IsJacquetTermOfOrder lN k Θ J₀ L r X' w') (s : ∀ c', Sect e l (bp k c') (X c'))
    (s' : ∀ c', Sect e l (bp k c') (X' c')) : IsJacquetTermOfOrder lN k Θ J₀ L r (fun c' g => X c' g + X' c' g) fun g => w g + w' g := by
  obtain ⟨D, V, d, d0, p, t⟩ := h
  obtain ⟨D', V', d', d0', p', t'⟩ := h'
  refine ⟨fun c' => D c' * D' c', _, d.mul d', mul_ne_zero d0 d0', (((p.smul d').add (p'.smul d)
    (fun c' => ArchimedeanHeightBounds.sect_smul (ArchimedeanHeightBounds.sect_smul (s c') _) _) fun c' => ArchimedeanHeightBounds.sect_smul (ArchimedeanHeightBounds.sect_smul (s' c') _) _)).congr
    fun c' g => by ring, fun g => ((t g).add (t' g)).congr' ?_⟩
  filter_upwards [ev_ne hL d d0, ev_ne hL d' d0'] with τ a b
  have t0 := pow_ne_zero r a.2
  have a1 := a.1
  have b1 := b.1
  field_simp
theorem IsJacquetTermOfOrder.zero : IsJacquetTermOfOrder lN k Θ J₀ L r (fun _ _ => 0) fun _ => 0 :=
  ⟨fun _ => 1, fun _ _ => 0, differentiable_const _, one_ne_zero, ⟨fun _ => differentiable_const _, fun c' _ g => by simp [Jac]⟩,
    fun g => by simp⟩
theorem sect_sum {ι : Type} (s : Finset ι) {μ : Par K m} {Y : ι → ArchimedeanGL₃ K m → ℂ} (h : ∀ i, Sect e l μ (Y i)) :
    Sect e l μ fun g => ∑ i ∈ s, Y i g :=
  ⟨continuous_finsetSum _ fun i _ => (h i).1, fun b g hb => by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => (h i).2 b g hb⟩
theorem IsJacquetTermOfOrder.sum (hL : Continuous L) {ι : Type} (s : Finset ι) {Y : ι → Par K m → ArchimedeanGL₃ K m → ℂ} {v : ι → ArchimedeanGL₃ K m → ℂ}
    (h : ∀ i, IsJacquetTermOfOrder lN k Θ J₀ L r (Y i) (v i)) (hs : ∀ i c', Sect e l (bp k c') (Y i c')) :
    IsJacquetTermOfOrder lN k Θ J₀ L r (fun c' g => ∑ i ∈ s, Y i c' g) fun g => ∑ i ∈ s, v i g := by
  induction s using Finset.induction_on with
  | empty => simpa using IsJacquetTermOfOrder.zero
  | insert a t ha ih =>
    simp only [Finset.sum_insert ha]
    exact (h a).add hL ih (hs a) fun c' => sect_sum t fun i => hs i c'
end lim
end FontaineMazurTheory.J.C
