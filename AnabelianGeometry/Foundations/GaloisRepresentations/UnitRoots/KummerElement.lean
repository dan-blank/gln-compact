import AnabelianGeometry.Foundations.Statements.Tripod.SmallImage

noncomputable section

namespace PadicSections
namespace G
namespace AffineCurveCorrespondences
namespace UnitRootSeriesOnCovers

open B HR OrderBoundAtPoint RamifiedWittVectors FunctionFieldLFunctionRoots EulerProductAndPowerSums

section
variable {K : Type} [Field K] (p l : ℕ) [Fact p.Prime] [Fact l.Prime] [CharP K p]
def IsUnitRootKummerElement₂ (𝒪 : ValuationSubring (EllAdicAlgClosure l)) (r₀ : 𝒪 →+* kF (K := K) p) (X : Cv K) (a : ℕ) (t : HE.GK K → EllAdicAlgClosure l) (α : HE.Cl K) : Prop := 1 ≤ a ∧ α ≠ 0 ∧ α ^ (p ^ a - 1) ∈ SubfieldWithFiniteConstants p (X.F : Set (HE.Cl K)) a ∧
  {v : ValuationSubring X.F | ∃ w g n, w.comap (algebraMap X.F (HE.Cl K)) = v ∧ Gd X.F X.S w ∧ g ∈ X.G ∧ HE.Fr p g w n ∧ 𝒪.valuation (t g) ≠ 1}.Finite ∧
  ∃ j m : ℕ, Nat.Coprime m l ∧ ∀ w g (n : ℕ) (x : 𝒪), Gd X.F X.S w → g ∈ X.G → HE.Fr p g w (a * n) → (x : EllAdicAlgClosure l) = t g → IsUnit x → 
    (((r₀ x : kF (K := K) p) : HE.Cl K) * g α) ^ l ^ j = α ^ l ^ j ∧ g α ^ m = α ^ m
end

end UnitRootSeriesOnCovers
end AffineCurveCorrespondences
end G
end PadicSections
