import AnabelianGeometry.Foundations.ClassFieldTheory.ArtinSchreierCharacter.Reciprocity
import AnabelianGeometry.Foundations.Valuations.ConstantExtensionPlaces.ResidueFieldEmbeddings

noncomputable section
open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots₂

open FunctionFieldLFunctionRoots

variable {ka K : Type} [Field ka] [Field K] [Algebra ka K]

def residueTraceAtPlace (x : B.HPlace ka K) (f : K) : ka :=
  if h : f ∈ x.1 then
    @Algebra.trace ka (IsLocalRing.ResidueField x.1) _ _ (PlaceResidueAlgebra x) (IsLocalRing.residue x.1 ⟨f, h⟩)
  else 0

def EverywhereIntegralIsConstant : Prop := ∀ (ka K : Type) [Field ka] [Finite ka] [Field K] [Algebra ka K], B.IsFunField ka K →
  ∀ h : K, (∀ x : B.HPlace ka K, h ∈ x.1) → h ∈ Set.range (algebraMap ka K)

def AbsoluteTraceTower : Prop := ∀ (p : ℕ), p.Prime →
  ∀ (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K], B.IsFunField ka K →
  ∀ (x : B.HPlace ka K) (f : K), f ∈ x.1 → ∀ n : ℕ, (n : IsLocalRing.ResidueField x.1) = asTr p x f →
    (n : ka) = ∑ i ∈ Finset.range (Nat.log p (Nat.card ka)), (residueTraceAtPlace x f) ^ (p ^ i)
