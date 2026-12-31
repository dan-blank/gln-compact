import AnabelianGeometry.Foundations.Statements.Tripod.Hypotheses
import AnabelianGeometry.Foundations.LFunctions.CharacterSums.Gauss

noncomputable section

namespace PadicSections
namespace G
namespace AffineCurveCorrespondences

open B HR OrderBoundAtPoint RamifiedWittVectors FunctionFieldLFunctionRoots EulerProductAndPowerSums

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
def Cor (X Y : Cv K) (C : Subgroup (HE.GK K × HE.GK K)) : Prop := IsClosed (C : Set (HE.GK K × HE.GK K)) ∧ (∀ g, g ∈ X.G ↔ ∃ g', (g, g') ∈ C) ∧
  (∀ q ∈ C, q.2 ∈ Y.G ∧ ∀ c ∈ HE.kSet (K := K) p, q.1 c = q.2 c) ∧ IsOpen {g' : HE.GK K | ∃ g, (g, g') ∈ C} ∧
  (∀ g', ((1 : HE.GK K), g') ∈ C ↔ g' ∈ GeometricProLKernelSet p l Y) ∧ ∀ w, Gd X.F X.S w → ∀ i ∈ X.G, HE.InertAt i w → (i, (1 : HE.GK K)) ∈ C
def AreDegreesAndFrobeniusElements (X : Cv K) (a : ℕ) (dg : X.I → ℕ) (g : X.I → X.G) : Prop := ∀ v : X.I, Nat.card (IsLocalRing.ResidueField v.1) = p ^ (a * dg v) ∧
  ∃ w : ValuationSubring (HE.Cl K), w.comap (algebraMap X.F (HE.Cl K)) = v.1 ∧ HE.Fr p (g v).1 w (a * dg v)
def ForallGlobalFunctionField (P : ∀ (p l : ℕ) [Fact p.Prime] [Fact l.Prime] (K : Type) [Field K] [CharP K p], Prop) : Prop := ∀ (p l : ℕ) [Fact p.Prime] [Fact l.Prime], p ≠ l →
  ∀ (ka K : Type) [Field ka] [Finite ka] [Field K] [CharP K p] [Algebra ka K], IsFunField ka K → P p l K
variable [Fact l.Prime]
def Rp (X : Cv K) {m : Type} [Fintype m] [DecidableEq m] (W : X.G →* Matrix.GeneralLinearGroup m (EllAdicAlgClosure l)) : Prop :=
  (∀ i k, Continuous fun g => (W g).val i k) ∧ (∃ L : IntermediateField ℚ_[l] (EllAdicAlgClosure l), FiniteDimensional ℚ_[l] L ∧ ∀ g i k, (W g).val i k ∈ L) ∧
  ∀ g : X.G, g.1 ∈ GeometricProLKernelSet p l X → W g = 1
def IsLSeriesOfRepresentation (X : Cv K) (a : ℕ) {m : Type} [Fintype m] [DecidableEq m] (W : X.G →* Matrix.GeneralLinearGroup m (EllAdicAlgClosure l)) (Λ : PowerSeries (EllAdicAlgClosure l)) : Prop :=
  ∀ dg g, AreDegreesAndFrobeniusElements p X a dg g → HasLogDerivativePowerSums Λ fun n => ∑ᶠ v ∈ {v : X.I | dg v ∣ n}, (dg v : EllAdicAlgClosure l) * (W (g v) ^ (n / dg v)).val.trace
def PP (X : Cv K) (a : ℕ) {m : Type} [Fintype m] [DecidableEq m] (W : X.G →* Matrix.GeneralLinearGroup m (EllAdicAlgClosure l)) (P : Polynomial (EllAdicAlgClosure l)) : Prop :=
  ∃ (Λ : PowerSeries (EllAdicAlgClosure l)) (ε : Multiset (EllAdicAlgClosure l)), IsLSeriesOfRepresentation p l X a W Λ ∧ Λ * (ε.map fun e => 1 - PowerSeries.C ((p : EllAdicAlgClosure l) ^ a * e) * PowerSeries.X).prod = P ∧
    ∀ e ∈ ε, ∀ w (g : X.G) (n : ℕ), Gd X.F X.S w → HE.Fr p g.1 w (a * n) → (W g).val.charpoly.IsRoot (e ^ n)
def IsNonconstantExceptionalUnit (Y : Cv K) (y : HE.Cl K) : Prop := y ∈ Y.F ∧ y ∉ HE.kSet (K := K) p ∧ ∀ w, Gd Y.F Y.S w → w.valuation y = 1 ∧ w.valuation (y - 1) = 1
def Rx (Y : Cv K) (y : HE.Cl K) (θ : kF (K := K) p →*₀ EllAdicAlgClosure l) (N x₁ x₂ : ℕ) (ρ : Y.G →* Matrix.GeneralLinearGroup (Fin 2) (EllAdicAlgClosure l)) : Prop := Rp p l Y ρ ∧
  ∀ w (g : Y.G) (n : ℕ) (y₀ : kF (K := K) p), Gd Y.F Y.S w → HE.Fr p g.1 w n → w.valuation (y - (y₀ : HE.Cl K)) < 1 →
    (ρ g).val.trace = -∑ᶠ z ∈ {z : kF (K := K) p | z ^ p ^ n = z}, θ (z ^ x₁ * ((z - 1) / (z - y₀)) ^ x₂) ^ ((p ^ n - 1) / N) ∧
    (ρ g).val.det = (p : EllAdicAlgClosure l) ^ n * θ (y₀ ^ x₁ / y₀ ^ x₂) ^ ((p ^ n - 1) / N)
def R1 : Prop := ForallGlobalFunctionField fun p l _ _ K _ _ => ∀ (Y : Cv K) (a b x₁ x₂ : ℕ) y (θ : kF (K := K) p →*₀ EllAdicAlgClosure l), Y.IsAdmissibleCurve p a → IsNonconstantExceptionalUnit p Y y → Function.Injective θ →
  l ^ b ∣ p ^ a - 1 → ¬ l ^ b ∣ x₁ → ¬ l ^ b ∣ x₂ → ∃ ρ, Rx p l Y y θ (l ^ b) x₁ x₂ ρ


end AffineCurveCorrespondences
end G
end PadicSections
