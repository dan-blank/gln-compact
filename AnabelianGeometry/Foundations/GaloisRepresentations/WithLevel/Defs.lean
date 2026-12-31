import Mathlib
import AnabelianGeometry.Foundations.GaloisRepresentations.OrdinaryPlaces.Statements
import AnabelianGeometry.Foundations.AutomorphicForms.WhittakerSums.Statement

noncomputable section

open scoped Classical

namespace PadicSections
namespace G
namespace PuncturedLineFrobeniusOrbits

def IsLevelRepresentation (l : ℕ) [Fact l.Prime] (k : ℕ) {C E : Type} [Field C] [Field E] [Algebra ℚ_[l] E]
    [TopologicalSpace E] (S : Set (ValuationSubring C))
    (W : HE.GK C →* Matrix.GeneralLinearGroup (Fin 2) E) : Prop :=
  (∀ i j, Continuous fun g => (W g : Matrix (Fin 2) (Fin 2) E) i j) ∧
    (∀ w : ValuationSubring (HE.Cl C), w ≠ ⊤ → HE.below w ∉ S → ∀ g, HE.InertAt g w → W g = 1) ∧
    ∀ g i j, FunctionFieldLFunctionRoots.InPowMulIntegralClosure l k ((W g : Matrix (Fin 2) (Fin 2) E) i j - (1 : Matrix (Fin 2) (Fin 2) E) i j)

def LevelFourOrdinaryFiniteness : Prop :=
  ∀ (l p : ℕ) [Fact l.Prime], p.Prime → l ≠ p → ∀ v : Valuation (FunctionFieldLFunctionRoots.EllAdicAlgClosure l) NNReal,
    v (p : FunctionFieldLFunctionRoots.EllAdicAlgClosure l) < 1 →
  ∀ (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K], B.IsFunField ka K →
  ∀ (E : Type) [Field E] [Algebra ℚ_[l] E] [FiniteDimensional ℚ_[l] E] [TopologicalSpace E]
    [IsModuleTopology ℚ_[l] E] (j : E →ₐ[ℚ_[l]] FunctionFieldLFunctionRoots.EllAdicAlgClosure l) (S : Set (ValuationSubring K)),
    S.Finite → ∀ W : HE.GK K →* Matrix.GeneralLinearGroup (Fin 2) E, IsLevelRepresentation l 4 S W →
    (∃ w : ValuationSubring (HE.Cl K), w ≠ ⊤ ∧ HE.below w ∉ S ∧ FunctionFieldLFunctionRoots.OrdAt l v j W w) →
    {s : ValuationSubring K | s ≠ ⊤ ∧ s ∉ S ∧
      ∃ w : ValuationSubring (HE.Cl K), HE.below w = s ∧ ¬ FunctionFieldLFunctionRoots.OrdAt l v j W w}.Finite

def LevelFourOrdinaryRationalPlace : Prop :=
  ∀ (l p : ℕ) [Fact l.Prime], p.Prime → l ≠ p → ∀ v : Valuation (FunctionFieldLFunctionRoots.EllAdicAlgClosure l) NNReal,
    v (p : FunctionFieldLFunctionRoots.EllAdicAlgClosure l) < 1 →
  ∀ (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K], B.IsFunField ka K →
  ∀ (E : Type) [Field E] [Algebra ℚ_[l] E] [FiniteDimensional ℚ_[l] E] [TopologicalSpace E]
    [IsModuleTopology ℚ_[l] E] (j : E →ₐ[ℚ_[l]] FunctionFieldLFunctionRoots.EllAdicAlgClosure l) (S : Set (ValuationSubring K)),
    S.Finite → ∀ W : HE.GK K →* Matrix.GeneralLinearGroup (Fin 2) E, IsLevelRepresentation l 4 S W →
  ∀ x0 : B.HPlace ka K, x0.deg = 1 → x0.1 ∉ S →
    (∃ w : ValuationSubring (HE.Cl K), HE.below w = x0.1 ∧ FunctionFieldLFunctionRoots.OrdAt l v j W w) →
  ∀ Si : Finset (B.HPlace ka K), (∀ s ∈ S, s ≠ ⊤ → ∃ V ∈ Si, V.1 = s) →
    (∀ V : B.HPlace ka K, V ∉ Si → ∀ w : ValuationSubring (HE.Cl K), HE.below w = V.1 →
      FunctionFieldLFunctionRoots.OrdAt l v j W w) →
  ∀ (a : K) (D : B.HDiv ka K), a ≠ 0 → B.IsDivOf ka K a D →
    (∀ V ∈ Si, V.1.valuation (a - 1) < 1) →
  ∀ (fr : B.HPlace ka K → HE.GK K) (fw : B.HPlace ka K → ValuationSubring (HE.Cl K)),
    (∀ V, HE.below (fw V) = V.1 ∧ HE.FrobAt (fr V) (fw V)) →
    v ((∏ᶠ V : B.HPlace ka K, (j (HE.tau W (fr V)) * (FunctionFieldLFunctionRoots.qw (fw V) : FunctionFieldLFunctionRoots.EllAdicAlgClosure l)) ^ (D V)) - 1) < 1

def Lev : Prop := LevelFourOrdinaryFiniteness ∧ LevelFourOrdinaryRationalPlace

variable {ka K : Type} [Field ka] [Field K] [Algebra ka K]

variable {l : ℕ} [Fact l.Prime]

end PuncturedLineFrobeniusOrbits
end G
end PadicSections
