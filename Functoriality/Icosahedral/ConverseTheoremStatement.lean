import Functoriality.Icosahedral.ConverseTheoremAbstract
import Functoriality.SmallRank.LFunctions.ConverseTheorem.Statement
import Functoriality.SmallRank.LFunctions.RankinSelberg.DecayStatements
open NumberField Filter MeasureTheory Complex Matrix
open scoped Classical
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace IcosahedralArtin.Cv
open AutomorphicRepresentationsGL hiding WBC
open AutomorphicRepresentationsGL.Loc (cp)
open AutomorphicComparison (Rp GLv)
open AdelicSymplecticBasics (Fv)
open LocalHarmonicAnalysis.FlathNumberField (jG tG AdeleRingProduct ArchimedeanCompletionProduct φK)
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (psi χK)
open RankinSelbergTheory (em archimedeanEmbedding iT ad adI χb PartialWhittakerCoefficient pW IsRationalFundamentalDomain Au IsSmoothBoundedCuspidal Fix Adm Fac AeS adelicBlockElement archimedeanBlockElement AdelicRowVector ArchimedeanGL₃)
open UnitaryConverseTheorem.Cp (IsGaugeBounded ser dualWhittaker₃ RationalUnipotentQuotient rho LocalWhittakerSpaces)
open UnitaryConverseTheorem (HasLocallyUniformModerateGrowth LocallyUniformAbsConv Pif AutFam LocFam GLFiniteAdeles)
theorem two_le_five : 2 ≤ 5 := by norm_num
section gen
variable {K : Type} [Field K] [NumberField K]
abbrev GG (K : Type) [Field K] [NumberField K] (n : ℕ) := RankinSelbergTheory.G K n
def bG (K : Type) [Field K] [NumberField K] : GG K 5 := rationalToAdelicGL₄ K _ (RankinSelbergTheory.wm K 5 2)
def ArchMatrixIntegral (l : Measure (Fin 2 → Fin 2 → ArchimedeanCompletionProduct K)) (B : ArchimedeanGL₃ K 5 → ℂ) (h : ArchimedeanGL₃ K 2) : ℂ := ∫ x, B (archimedeanBlockElement 5 h x * (bG K).1) ∂l
def ContinuesZetaIntegralGL2 (ν : Measure (ArchimedeanGL₃ K 2)) (α : ℝ) (a : ArchimedeanGL₃ K 2 → ℂ) (M : ℂ → ℂ) : Prop :=
  DifferentiableOn ℂ M {s | α < s.re} ∧ (∀ p q : ℝ, α < p → ∃ (C : ℝ) (N : ℕ), ∀ s : ℂ, p ≤ s.re → s.re ≤ q →
    ‖M s‖ ≤ C * (1 + |s.im|) ^ N) ∧ ∃ x₁ : ℝ, ∀ s : ℂ, x₁ < s.re →
    Integrable (fun h => a h * (adI h : ℂ) ^ (s - 3 / 2)) ν ∧ M s = ∫ h, a h * (adI h : ℂ) ^ (s - 3 / 2) ∂ν
def ArchFE5 (l : Measure (Fin 2 → Fin 2 → ArchimedeanCompletionProduct K)) (𝒲 : Set (ArchimedeanGL₃ K 5 → ℂ)) (ρ : Cusp K (Fin 2)) (α : ℝ) (g : ℂ → ℂ) : Prop :=
  ∃ w : ArchimedeanGL₃ K 2 → ℂ, Continuous w ∧ w ≠ 0 ∧ Fac false ρ w ∧ ∀ ν, RankinSelbergTheory.IsSec ν → ∀ W ∈ 𝒲, ∃ M Md : ℂ → ℂ,
    ContinuesZetaIntegralGL2 ν α (fun h => W (archimedeanEmbedding two_le_five h) * w h) M ∧ ContinuesZetaIntegralGL2 ν α (fun h => ArchMatrixIntegral l (TotallyRealFunctoriality.dualWhittakerArchimedean W) h * TotallyRealFunctoriality.dualWhittakerArchimedean w h) Md ∧
    ∀ s : ℂ, α < s.re → s.re < 1 - α → Md (1 - s) = g s * M s
def localTypeCharacterGL2 (u : AdelicSymplecticBasics.Pl K) (j : GLv (Fin 2) u) : ℂ := psi u (characterArgumentGL2 (SymplecticTransfer.unif u) j)
def HasInverseTypeVector (u : AdelicSymplecticBasics.Pl K) (ρ : Rp (GLv (Fin 2) u)) : Prop :=
  ∃ y : ρ.Y, y ≠ 0 ∧ ∀ j, InJ (SymplecticTransfer.unif u) j → ρ.π j y = (localTypeCharacterGL2 u j)⁻¹ • y
def AllK (P : ∀ (K : Type) [Field K] [NumberField K], Prop) : Prop := ∀ (K : Type) [Field K] [NumberField K], P K
def CuspidalTypeSupercuspidal : Prop := AllK fun K _ _ => ∀ (u : AdelicSymplecticBasics.Pl K) (ρ : Rp (GLv (Fin 2) u)), SymplecticTransfer.Unram u (psi u) → ρ.Good → HasInverseTypeVector u ρ → AutomorphicRepresentationsGL.SC ρ
end gen
open WeilDeligneTheory CharactersWithLocalConditions AutomorphicTensorProduct BaseChangeAndInduction
open LocalHarmonicAnalysis.LinkedSegments (supp)
variable {k : Fld} [NumberField k]
def NiceForTypeTwists (u : AutomorphicTensorProduct.Pl k) (l : Measure (Fin 2 → Fin 2 → ArchimedeanCompletionProduct k)) (φ : CD (∅ : Finset (AutomorphicTensorProduct.Pl k)) 5) (𝒲 : Set (ArchimedeanGL₃ k 5 → ℂ)) (x₀ : ℝ) : Prop :=
  ∃ c : ℂ, c ≠ 0 ∧ ∀ ρ : Cusp k (Fin 2), ρ.Unitary → HasInverseTypeVector u (ρ.loc u) → ∃ (α : ℝ) (g E Ed : ℂ → ℂ),
  0 ≤ α ∧ α < 1 / 2 ∧ ArchFE5 l 𝒲 ρ α g ∧ Differentiable ℂ E ∧ RankinSelbergTheory.Poly E ∧ Differentiable ℂ Ed ∧ RankinSelbergTheory.Poly Ed ∧
  ∀ P Pd ε, φ.LE ρ P Pd ε → (∀ s : ℂ, x₀ ≤ s.re →
      HasProd (fun v : AutomorphicTensorProduct.Pl k => ((φ.D v).map fun a => evq v (P v a) s).prod⁻¹) (E s) ∧
      HasProd (fun v : AutomorphicTensorProduct.Pl k => ((φ.D v).map fun a => evq v (Pd v a) s).prod⁻¹) (Ed s)) ∧
    ∀ s : ℂ, α < s.re → s.re < 1 - α → E s = c * g s * (∏ᶠ v : AutomorphicTensorProduct.Pl k, ((φ.D v).map fun a => ε v a s).prod) * Ed (1 - s)
structure Dat (k : Fld) [NumberField k] where
  u : AutomorphicTensorProduct.Pl k
  l : Measure (Fin 2 → Fin 2 → ArchimedeanCompletionProduct k)
  φ : CD (∅ : Finset (AutomorphicTensorProduct.Pl k)) 5
  ω : Hecke k
  𝒲 : Set (ArchimedeanGL₃ k 5 → ℂ)
  x₀ : ℝ
  unr : SymplecticTransfer.Unram u (psi u)
  haar : l.IsAddHaarMeasure
  uh : UH ω
  loc : ∀ v, IrrM (ψv v) (φ.D v) ∧ ccM ((φ.D v).bind supp) = lch ω v
  fam : TotallyRealFunctoriality.WhittakerFamily (n := 4) ω 𝒲
  nice : NiceForTypeTwists u l φ 𝒲 x₀
def ConverseTheoremGL5 : Prop := ∀ (k : Fld) [NumberField k] (D : Dat k),
  ∃ A : Isob k, rank A = 5 ∧ ∀ v, v ≠ D.u → isobaricSupport A v = (D.φ.D v).bind supp ∧ (UnrS (D.φ.D v) → SphI A v)
end IcosahedralArtin.Cv
