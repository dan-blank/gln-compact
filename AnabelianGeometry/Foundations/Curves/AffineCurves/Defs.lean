import AnabelianGeometry.Foundations.Statements.Tripod.Main

noncomputable section

namespace PadicSections
namespace G
namespace AffineCurveCorrespondences

open B HR OrderBoundAtPoint RamifiedWittVectors FunctionFieldLFunctionRoots

variable {K : Type} [Field K] (p l : ℕ)
structure Cv (K : Type) [Field K] where
  F : IntermediateField K (HE.Cl K)
  S : Set (ValuationSubring F)
abbrev Cv.G (X : Cv K) : Subgroup (HE.GK K) := X.F.fixingSubgroup
abbrev Cv.I (X : Cv K) : Type := {v : ValuationSubring X.F // v ≠ ⊤ ∧ v ∉ X.S}
def Cv.IsAdmissibleCurve (X : Cv K) (p a : ℕ) : Prop := FiniteDimensional K X.F ∧ X.S.Finite ∧ 1 ≤ a ∧ (∀ c ∈ HE.kSet (K := K) p, c ∈ X.F ↔ c ^ p ^ a = c) ∧
  (3 : ℕ∞) ≤ {v | v ∈ X.S ∧ v ≠ ⊤}.encard
def GeometricProLKernelSet (X : Cv K) : Set (HE.GK K) := {g | ∀ U : Subgroup (HE.GK K), IsOpen (U : Set (HE.GK K)) → U ≤ X.G → (∀ h ∈ X.G, ∀ u ∈ U, h * u * h⁻¹ ∈ U) →
  (∀ w, Gd X.F X.S w → ∀ i ∈ X.G, HE.InertAt i w → i ∈ U) → (∀ h ∈ HE.barPart (K := K) p X.G, ∃ e : ℕ, h ^ l ^ e ∈ U) → g ∈ U}
def AreDegreesAndFrobeniusElements (X : Cv K) (a : ℕ) (dg : X.I → ℕ) (g : X.I → X.G) : Prop := ∀ v : X.I, Nat.card (IsLocalRing.ResidueField v.1) = p ^ (a * dg v) ∧
  ∃ w : ValuationSubring (HE.Cl K), w.comap (algebraMap X.F (HE.Cl K)) = v.1 ∧ HE.Fr p (g v).1 w (a * dg v)
def ForallGlobalFunctionField (P : ∀ (p l : ℕ) [Fact p.Prime] [Fact l.Prime] (K : Type) [Field K] [CharP K p], Prop) : Prop := ∀ (p l : ℕ) [Fact p.Prime] [Fact l.Prime], p ≠ l →
  ∀ (ka K : Type) [Field ka] [Finite ka] [Field K] [CharP K p] [Algebra ka K], IsFunField ka K → P p l K
variable [Fact l.Prime]
def Rp (X : Cv K) {m : Type} [Fintype m] [DecidableEq m] (W : X.G →* Matrix.GeneralLinearGroup m (EllAdicAlgClosure l)) : Prop :=
  (∀ i k, Continuous fun g => (W g).val i k) ∧ (∃ L : IntermediateField ℚ_[l] (EllAdicAlgClosure l), FiniteDimensional ℚ_[l] L ∧ ∀ g i k, (W g).val i k ∈ L) ∧
  ∀ g : X.G, g.1 ∈ GeometricProLKernelSet p l X → W g = 1
end AffineCurveCorrespondences
end G
end PadicSections
