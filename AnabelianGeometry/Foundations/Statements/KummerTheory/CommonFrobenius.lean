import AnabelianGeometry.Foundations.Statements.KummerTheory.OrderAtPlace
import AnabelianGeometry.Foundations.FundamentalGroups.ProLTower.Clauses

noncomputable section

namespace PadicSections
namespace G
namespace AffineCurveCorrespondences

open B HR OrderBoundAtPoint RamifiedWittVectors FunctionFieldLFunctionRoots EulerProductAndPowerSums
variable {K : Type} [Field K] (p l : ℕ) [Fact p.Prime] [Fact l.Prime] [CharP K p]
abbrev GeometricGaloisSubgroup₃ (X : Cv K) : Subgroup (HE.GK K) := X.G ⊓ fixingSubgroup (HE.GK K) (HE.kSet (K := K) p)
def HasFrobeniusDegree₃ (g : HE.GK K) (n : ℕ) : Prop := ∀ c ∈ HE.kSet (K := K) p, g c = c ^ p ^ n
def Kx (ζ : ℕ → HE.Cl K) (cy : HE.GK K → ℤ_[l]ˣ) (χ : HE.Cl K → HE.GK K → ℤ_[l]) : Prop := (∀ e, IsPrimitiveRoot (ζ e) (l ^ e) ∧ ζ (e + 1) ^ l = ζ e) ∧
  (∀ σ e, σ (ζ e) = ζ e ^ (cy σ : ℤ_[l]).appr e) ∧ ∀ f g, f ≠ 0 → HasFrobeniusDegree₃ p g 0 → g f = f → ∀ e φ, φ ^ l ^ e = f → g φ = ζ e ^ (χ f g).appr e * φ
def Tm : Prop := ForallGlobalFunctionField fun p l _ _ K _ _ => ∀ ζ cy χ, Kx (K := K) p l ζ cy χ → ∀ (X : Cv K) w t, FiniteDimensional K X.F → IsUniformiserOfSubfield (ConstantFieldCompositum₄ p X) w t →
  (∀ κ : ℤ_[l], ∃ i ∈ X.G, HE.InertAt i w ∧ χ t i = κ) ∧ ∀ i ∈ X.G, HE.InertAt i w → (χ t i = 0 → i ∈ GeometricProLKernelSet p l X) ∧
    ∀ u ∈ ConstantFieldCompositum₄ p X, ∀ n : ℤ, w.valuation u = w.valuation t ^ n → χ u i = n * χ t i
def IsTripodRadical (y : HE.Cl K) (φ : HE.Cl K) : Prop := ∃ e : ℕ, φ ^ l ^ e = y ∨ φ ^ l ^ e = 1 - y
def Sk (C C₀ : Subgroup (HE.GK K × HE.GK K)) (y : HE.Cl K) : Prop := ∀ h h' h'', HasFrobeniusDegree₃ p h 0 → (h, h') ∈ C → (h, h'') ∈ C₀ → ∀ φ, IsTripodRadical l y φ → h' φ = h'' φ
end AffineCurveCorrespondences
end G
end PadicSections

end
