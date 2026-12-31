import Mathlib
import AnabelianGeometry.Foundations.ModuliSpaces.DefinableFamilies.Spaces
import AnabelianGeometry.Foundations.ModuliSpaces.LabelledCurves.CanonicalBasis
import AnabelianGeometry.Foundations.ModuliSpaces.LabelledCurves.Base

noncomputable section

namespace PadicSections
namespace G
namespace FixedPointSeriesCongruence
open HR Function Classical LabelledCurveModuli B

def LevelQuotientKernel {k : Type} [Field k] {n : ℕ} (X : Cu k n) (l : ℕ) (D : Set (HPlace k X.L)) (j : ℕ) : Subgroup X.G :=
  (Subgroup.normalClosure (⋃ V ∉ D, X.Can 1 1 V) ⊔ FrattiniFrame.frattiniSeries₂ X.G l j).topologicalClosure
structure Fa where
  (p l b g n : ℕ)
  k : Type
  [fk : Field k]
  I : Type
  X : I → Cu k (n + 1)
  ζ : I → k
  x : ∀ i, ℕ → (X i).L
  y : I → CanonicalBasisIndex g n → k
attribute [instance] Fa.fk
variable (Φ : Fa)
abbrev Fa.UnlabelledPlace (i : Φ.I) : Type := {V : HPlace Φ.k (Φ.X i).L // V ∉ Set.range (Φ.X i).S}
abbrev Fa.FrobeniusExponentPair (i : Φ.I) : Type := {q : ((Φ.X i).A ≃+* (Φ.X i).A) × ℕ // 1 ≤ q.2 ∧ (Φ.X i).IsFrobeniusOfExponent₂ (Φ.p ^ q.2) q.1 ∧ Φ.ζ i ^ Φ.p ^ q.2 = Φ.ζ i}
abbrev Fa.TestDatumType : Type 1 := {q : TestDatum Φ.l (Φ.n + 1) × ℕ // q.1.b = Φ.b ∧ (∀ h : MulAut q.1.Γ × Equiv.Perm (Fin q.1.r),
  (∀ c, h.1 '' q.1.C c = q.1.C (Sum.map id h.2 c)) → h ∈ q.1.H) ∧
  ∀ i, ∀ m ∈ HurwitzSet (Φ.X i) q.1 (Φ.ζ i), m.2.ker = LevelQuotientKernel (Φ.X i) Φ.l (Set.range (Sum.elim (Φ.X i).S m.1)) q.2}
abbrev Fa.Fm (τ : Φ.TestDatumType) (i : Φ.I) : Type := HurwitzSet (Φ.X i) τ.1.1 (Φ.ζ i)
structure CA where
  pw : ∀ {i}, Φ.FrobeniusExponentPair i → ℕ → Φ.FrobeniusExponentPair i
  ac : ∀ {i}, Φ.FrobeniusExponentPair i → Equiv.Perm (Φ.UnlabelledPlace i)
  sm : ∀ {τ i}, τ.1.1.H → Φ.Fm τ i → Φ.Fm τ i
  pt : ∀ {τ i}, Φ.Fm τ i → Fin τ.1.1.r → Φ.UnlabelledPlace i
  mv : ∀ {τ i}, Φ.FrobeniusExponentPair i → Φ.Fm τ i → Φ.Fm τ i
variable {Φ} (c : CA Φ)
variable (Φ) (Γ : Type) [Group Γ] (r s : ℕ) (H : Fin s → Subgroup Γ)
variable {Φ Γ r s H}
end FixedPointSeriesCongruence
end G
end PadicSections
