import Functoriality.SmallRank.AutomorphicForms.CyclicBaseChange.Statement
import Functoriality.SmallRank.AutomorphicForms.Definitions.ArchimedeanPlaces
import Functoriality.Statements.AutomorphicForms.AdmissibleFields.ConjugateFields
import Functoriality.Statements.Assembly.LocalGlobal.RegularParameters
import Functoriality.Statements.Statements.AutomorphicRepresentations.Main
import Functoriality.Statements.Statements.AutomorphicRepresentations.TemperednessRigidity
import Functoriality.Statements.Statements.AutomorphicRepresentations.ParameterExistence
import Functoriality.Statements.AutomorphicForms.ConstantTerm.Basic
import Functoriality.Statements.AutomorphicForms.ConstantTerm.BlockUnipotent
import Functoriality.Statements.AutomorphicForms.ConstantTerm.LeviCentreFinite
import Functoriality.Statements.AutomorphicForms.ConstantTerm.Descent
import Functoriality.Statements.AutomorphicForms.ConstantTerm.FrobeniusReciprocity
import Functoriality.Statements.AutomorphicForms.ConstantTerm.MonicPolynomialFactors
import Functoriality.Statements.ArchimedeanParameters.ContinuousCharacters
import Functoriality.TensorProducts.Statements.TensorProducts
open NumberField Filter Complex
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace FontaineMazurTheory
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk Langlands WBC
open CharactersWithLocalConditions (Fld)
open WeilDeligneTheory (ptV)
open AutomorphicComparison (Rp GLv)
open SymplecticTransfer (rt)
open RankinSelbergTheory (ArchimedeanGL₃ GF)
open UnitaryConverseTheorem (LocalFunctionSpaces Pif LocFam HasLocallyUniformModerateGrowth GLFiniteAdeles)
open LocalHarmonicAnalysis.LinkedSegments (cl supp)
open BaseChangeAndInduction (CD ccM lch UH MeromorphicEq)
open AutomorphicTensorProduct (ψv)
open TotallyRealFunctoriality (WhittakerFamily TpA)
open ArchimedeanWhittakerTheory.R (IsDiscreteSeriesBlockData bp cn cZ Str)
open CyclicBaseChange.C (BlockParityCondition blockRealParameter prC invArchLFactorOfParameters ArchEntireContinuation IAb NiceX CriticalStripHolomorphy)
open AutomorphicRepComparison (Fa IsAdelicLieCompactSubmodule IsIrreducibleAdelicSubquotient IsRep IsSubquotientLocalComponent SubquotientReceivesModule HasSubquotientSatakeParameter StdAt AtI famC InIndI)
open ArchimedeanWeilGroup (IsStandardRealParameter IsStandardComplexParameter RealParameter₃ ComplexParameter₄)
section arch
variable {K : Type} [Field K] [NumberField K] {n m : ℕ}
def archimedeanPureTensor (f : RP K → GL (Fin m) ℝ → ℂ) (f' : CP K → GL (Fin m) ℂ → ℂ) (g : ArchimedeanGL₃ K m) : ℂ := (∏ w, f w (g.1 w)) * ∏ w, f' w (g.2 w)
def ArchimedeanTensorSubmodule (P : RP K → Submodule ℂ (GL (Fin m) ℝ → ℂ)) (Q : CP K → Submodule ℂ (GL (Fin m) ℂ → ℂ)) : Submodule ℂ (ArchimedeanGL₃ K m → ℂ) :=
  Submodule.span ℂ {F | ∃ f f', (∀ w, f w ∈ P w) ∧ (∀ w, f' w ∈ Q w) ∧ F = archimedeanPureTensor f f'}
def Der {𝕜 : Type} [RCLike 𝕜] (j : GL (Fin m) 𝕜 →* RamanujanSelberg.GK K m) (X : Matrix (Fin m) (Fin m) 𝕜) (W W' : ArchimedeanGL₃ K m → ℂ) : Prop :=
  ∀ g, HasDerivAt (fun t : ℝ => W (g * (j (matrixExpGL X t)).1)) (W' g) 0
structure JMap (M : Submodule ℂ (ArchimedeanGL₃ K m → ℂ)) (𝒲 : Set (ArchimedeanGL₃ K m → ℂ)) (J : (ArchimedeanGL₃ K m → ℂ) →ₗ[ℂ] (ArchimedeanGL₃ K m → ℂ)) : Prop where
  mem : ∀ F ∈ M, J F ∈ 𝒲
  kk : ∀ F ∈ M, ∀ κ ∈ LocalHarmonicAnalysis.NumberFieldFlath.ArchimedeanMaximalCompactGL K m, J (rt κ F) = rt κ (J F)
  lie : AtI (K := K) (n := m) fun _ _ j => ∀ X, ∀ F ∈ M, Der j X (J F) (J (lieDerivativeAlong ((MonoidHom.fst _ _).comp j) X F))
  ne : ∃ F ∈ M, J F ≠ 0
def Ord (k : RP K → Fin m → ℕ) (c : ArchimedeanWhittakerTheory.Par K m) : Prop :=
  (∀ w, Antitone fun i => ((cn k c).1 w i).re) ∧ ∀ w, Antitone fun i => (c.2 w i).re
def HasSmallRealParts (b : ℝ) (k : RP K → Fin m → ℕ) (c : ArchimedeanWhittakerTheory.Par K m) : Prop := ∀ i, (∀ w, |((cn k c).1 w i).re| < b) ∧ ∀ w, |(c.2 w i).re| < b
end arch
section fin
variable {k : Fld} [NumberField k] {n N : ℕ}
structure StandardModuleDatum (S : Finset (AutomorphicTensorProduct.Pl k)) (N : ℕ) where
  φ : CD S N
  β : ∀ v : AutomorphicTensorProduct.Pl k, SymplecticTransfer.Blocks N
  Δ : ∀ (v : AutomorphicTensorProduct.Pl k) (i : Fin (β v).r), Rp (GLv ((β v).B i) v)
  lt : ∀ v ∉ S, IsLanglandsType (β v) (Δ v)
  cls : ∀ v ∉ S, φ.D v = Finset.univ.val.map fun i => cl (x := ptV k v) (Δ v i)
variable {S : Finset (AutomorphicTensorProduct.Pl k)}
def StandardModuleDatum.LocalStandardModule (d : StandardModuleDatum S N) (v : AutomorphicTensorProduct.Pl k) : Rp (GLv (Fin N) v) := parabolicProduct (d.β v) (d.Δ v)
def StandardModuleDatum.P (d : StandardModuleDatum S N) : LocalFunctionSpaces S N := fun v => Submodule.span ℂ (Wh (d.LocalStandardModule v.1) (ψv v.1))
def StandardModuleDatum.par (d : StandardModuleDatum S N) (v : AutomorphicTensorProduct.Pl k) : WeilDeligneTheory.Par (ptV k v) := ∑ i, rec' (ptV k v) _ (d.Δ v i)
structure ConverseTheoremStandardData (k : Fld) [NumberField k] (n : ℕ) where
  S : Finset (AutomorphicTensorProduct.Pl k)
  t : ∀ u : AutomorphicTensorProduct.Pl k, SimpleTraceFormula.SimpleSupercuspidalType u n
  d : StandardModuleDatum S (n + 1)
  ω : Hecke k
  𝒲 : Set (ArchimedeanGL₃ k (n + 1) → ℂ)
  x₀ : ℝ
  hn : 2 ≤ n
  ne : S.Nonempty
  uh : UH ω
  cc : ∀ v ∉ S, ccM ((d.φ.D v).bind supp) = lch ω v
  fam : WhittakerFamily ω 𝒲
  nice : NiceX t d.φ 𝒲 x₀
structure EquivariantAutomorphicBilinearMap (S : Finset (AutomorphicTensorProduct.Pl k)) (𝒲 : Set (ArchimedeanGL₃ k N → ℂ)) (P : LocalFunctionSpaces S N)
    (T : (ArchimedeanGL₃ k N → ℂ) → (GLFiniteAdeles k N → ℂ) →ₗ[ℂ] Fa k N) : Prop where
  add : ∀ W ∈ 𝒲, ∀ W' ∈ 𝒲, W + W' ∈ 𝒲 → ∀ ξ ∈ Pif P, T (W + W') ξ = T W ξ + T W' ξ
  smul : ∀ (c : ℂ), ∀ W ∈ 𝒲, c • W ∈ 𝒲 → ∀ ξ ∈ Pif P, T (c • W) ξ = c • T W ξ
  au : ∀ W ∈ 𝒲, ∀ ξ ∈ Pif P, RankinSelbergTheory.Au (T W ξ) ∧ HasLocallyUniformModerateGrowth (T W ξ) ∧ ∃ U : Subgroup (GF k N), IsOpen (U : Set (GF k N)) ∧ RankinSelbergTheory.Fix U (T W ξ)
  inf : ∀ W ∈ 𝒲, ∀ ξ ∈ Pif P, ∀ x, T (rt x W) ξ = rt ((x, 1) : RamanujanSelberg.GK k N) (T W ξ)
  fin : ∀ W ∈ 𝒲, ∀ ξ ∈ Pif P, ∀ h ∈ FiniteAdelicGLAwayFrom S N, T W (rt h ξ) = rt ((1, h) : RamanujanSelberg.GK k N) (T W ξ)
  der : AtI (K := k) (n := N) fun _ _ j => ∀ X, ∀ W ∈ 𝒲, ∀ W' ∈ 𝒲, Der j X W W' → ∀ ξ ∈ Pif P, ∀ g,
    HasDerivAt (fun t : ℝ => T W ξ (g * j (matrixExpGL X t))) (T W' ξ g) 0
  ne : ∀ W ∈ 𝒲, W ≠ 0 → ∃ ξ ∈ Pif P, T W ξ ≠ 0
end fin
def TowerPoleOrdersAllFields : Prop := ∀ (k : Fld) [NumberField k], CriticalStripHolomorphy k
end FontaineMazurTheory
