import Functoriality.SmallRank.AutomorphicForms.GL2BaseChange.Defs
import Functoriality.SmallRank.Statements.BaseChangeAndInduction.Part04
import Functoriality.SmallRank.AutomorphicForms.TensorProducts.JordanChains
import Functoriality.SmallRank.Statements.CMFields.TensorSymmetricPowers
open NumberField Matrix MeasureTheory Filter Topology
open scoped Classical ComplexConjugate ContDiff
set_option linter.unusedVariables false
noncomputable section
namespace CyclicBaseChange.E
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk WBC
open AutomorphicRepresentationsGL.Loc (cp)
open AutomorphicComparison (GLv)
open AdelicSymplecticBasics (Fv)
open LocalHarmonicAnalysis.FlathNumberField (ArchimedeanCompletionProduct AdeleRingProduct φK adelicMatrixHom₂ jG)
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (χK psi)
open RankinSelbergTheory (G ArchimedeanGL₃ GF AdelicRowVector ArchimedeanRowVector IsRationalFundamentalDomain μV μI inf ad adI lr iT)
section top
open AdelicSymplecticBasics (Pl)
variable {K : Type} [Field K] [NumberField K] {k : ℕ}
abbrev YL (v : Pl K) (k : ℕ) := Y (GLv (Fin k) v) (Fin k → Fv K v)
def lift {v : Pl K} (g : X (Fv K v) k → ℂ) (x : YL v k) : ℂ :=
  if x.2.1 ∈ SymplecticTransfer.IntegralGLSubgroup v (Fin k) then g (mk (x.1 * x.2.1⁻¹).val x.2.2.1 (x.2.1.val *ᵥ x.2.2.2)) else 0
def splitCentreAverage₂ (ν : Measure (ArchimedeanGL₃ K k)) (h h' : ArchimedeanGL₃ K k → ℂ) (κ : ℝ → ℂ) (g : ArchimedeanGL₃ K k) : ℂ :=
  (∫ r : ℝ, SimpleTraceFormula.cv ν h (SimpleTraceFormula.adj h') ((scA (aI r) : G K k).1 * g)) * κ (Real.log (adI g))
structure Top (K : Type) [Field K] [NumberField K] (k : ℕ) where
  S' : Finset (Pl K)
  F : ∀ v : Pl K, YL v k → ℂ
  lcc : ∀ v ∈ S', SimpleTraceFormula.IsLocallyConstantCompactSupport₂ (F v)
  ν : Measure (ArchimedeanGL₃ K k)
  haar : ν.IsHaarMeasure
  h : Fin 6 → ArchimedeanGL₃ K k → ℂ
  sm : ∀ i, SimpleTraceFormula.SmI (h i)
  κ : Fin 2 → ℝ → ℂ
  κs : ∀ i, ContDiff ℝ ∞ (κ i) ∧ HasCompactSupport (κ i)
  P : Fin 2 → SchwartzMap (ArchimedeanRowVector K (Fin k)) ℂ
  v₂ : Pl K
  v₃ : Pl K
  m₂ : v₂ ∈ S'
  m₃ : v₃ ∈ S'
  t₂ : SimpleTraceFormula.SimpleSupercuspidalType v₂ k
  t₃ : SimpleTraceFormula.SimpleSupercuspidalType v₃ k
  e₂ : ∀ j ∈ t₂.J, ∀ a b x y, F v₂ (a * j, b, x, y) = conj (t₂.χ j) * F v₂ (a, b, x, y)
  e₃ : ∀ j ∈ t₃.J, ∀ a b x y, F v₃ (a, b * j, x, y) = conj (t₃.χ j) * F v₃ (a, b, x, y)
def Top.f (T : Top K k) (x : Y (G K k) (AdelicRowVector K (Fin k))) : ℂ :=
  splitCentreAverage₂ T.ν (SimpleTraceFormula.cv T.ν (T.h 4) (T.h 0)) (SimpleTraceFormula.cv T.ν (T.h 4) (T.h 1)) (T.κ 0) x.1.1 *
    splitCentreAverage₂ T.ν (SimpleTraceFormula.cv T.ν (T.h 5) (T.h 2)) (SimpleTraceFormula.cv T.ν (T.h 5) (T.h 3)) (T.κ 1) x.2.1.1 * T.P 0 (inf x.2.2.1) * T.P 1 (inf x.2.2.2) *
    (∏ v ∈ T.S', T.F v (cp v x.1.2, cp v x.2.1.2, cv v x.2.2.1, cv v x.2.2.2)) *
    if ∀ v ∉ T.S', cp v x.1.2 ∈ SymplecticTransfer.IntegralGLSubgroup v (Fin k) ∧ cp v x.2.1.2 ∈ SymplecticTransfer.IntegralGLSubgroup v (Fin k) ∧ ‖cv v x.2.2.1‖ ≤ 1 ∧ ‖cv v x.2.2.2‖ ≤ 1
    then 1 else 0
variable {v : Pl K}
end top
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicTensorProduct BaseChangeAndInduction
open LocalHarmonicAnalysis.LinkedSegments (Cl supp)
structure Dat (k : Fld) [NumberField k] where
  π : CF k
  two : π.rk = 2
  uni : π.f.Unitary
  C : UnitaryIdeleCharacterPair k
  Sig : Finset (AutomorphicTensorProduct.Pl k)
  sph : ∀ v ∉ Sig, SphI {π} v ∧
    satI {π} v = {(C.χ₁ (localIdeleEmbedding₂ v (SymplecticTransfer.unif v)) : ℂ), (C.χ₂ (localIdeleEmbedding₂ v (SymplecticTransfer.unif v)) : ℂ)}
  st : ∀ v ∈ Sig, C.χ₁ (localIdeleEmbedding₂ v (SymplecticTransfer.unif v)) = C.χ₂ (localIdeleEmbedding₂ v (SymplecticTransfer.unif v)) ∧ ∃ z : ℂ, z.re = 0 ∧
    (SymplecticTransfer.qv v : ℂ) ^ (-z) = C.χ₁ (localIdeleEmbedding₂ v (SymplecticTransfer.unif v)) ∧ isobaricSupport {π} v = {ch (nu _ (z + 1 / 2)), ch (nu _ (z - 1 / 2))}
  l : Fin 2 → CP k → ℤ
  t : Fin 2 → CP k → ℝ
  par : ∀ w, π.f.parC w = {(l 0 w, (t 0 w * Complex.I : ℂ)), (l 1 w, (t 1 w * Complex.I : ℂ))}
  arch : ∀ x : CP k → ℂˣ, (C.χ₁ ((1, x), 1) : ℂ) = ∏ w, chC (l 0 w) (t 0 w * Complex.I) (x w) ∧
    (C.χ₂ ((1, x), 1) : ℂ) = ∏ w, chC (l 1 w) (t 1 w * Complex.I) (x w)
def BaseChangeToSplittingField : Prop := TensorProductLocalParameters.ForallBaseFields fun k _ _ => ∀ (D : Dat k) (L : Fld) [NumberField L] (h : k ≤ L), (∀ v ∈ D.Sig, SplitIn h v) →
  ∃ A : Isob L, AutomorphicTensorProduct.Unit A ∧ rank A = 2 ∧ (∀ w, und h w ∉ D.Sig → SphI A w ∧ satI A w = (satI {D.π} (und h w)).map (· ^ fd h w)) ∧
    ∀ φ, isobaricInfinitesimalCharacter A φ = isobaricInfinitesimalCharacter {D.π} (φ.comp (incl h))
end CyclicBaseChange.E
