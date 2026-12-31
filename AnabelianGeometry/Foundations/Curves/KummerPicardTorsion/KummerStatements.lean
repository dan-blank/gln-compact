import AnabelianGeometry.Foundations.Curves.KummerPicardTorsion.Decomposition

noncomputable section

namespace PadicSections
namespace G

open HE

def IsKummerFieldSetting (p : ℕ) (ka K : Type) [Field ka] [Field K] [Algebra ka K]
    (L : Subfield (Cl K)) (hL : ClosureConstantField (K := K) p ≤ L) : Prop :=
  p.Prime ∧ B.IsFunField ka K ∧ (∀ a : K, algebraMap K (Cl K) a ∈ L) ∧
    (∃ T : Set (Cl K), T.Finite ∧
      L = Subfield.closure (Set.range (algebraMap K (Cl K)) ∪ (ClosureConstantField (K := K) p : Set (Cl K)) ∪ T)) ∧
    (letI := SubfieldInclusionAlgebra hL
     IsAlgClosed (ClosureConstantField (K := K) p) ∧ B.IsFunField (ClosureConstantField (K := K) p) L)

def GeomFixedRootMemField : Prop :=
  ∀ (p : ℕ) (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K]
    (L : Subfield (HE.Cl K)) (hL : ClosureConstantField (K := K) p ≤ L), IsKummerFieldSetting p ka K L hL →
    letI := SubfieldInclusionAlgebra hL
    ∀ n : ℕ, 1 ≤ n → ¬ p ∣ n → ∀ β : Cl K, (∀ g ∈ GeometricGroupOfSubfield L, g β = β) →
      β ^ n ∈ L → β ∈ L

end G
end PadicSections

end
