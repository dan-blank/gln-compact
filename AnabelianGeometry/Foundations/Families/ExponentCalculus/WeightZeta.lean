import Mathlib
import AnabelianGeometry.Foundations.Families.ExponentCalculus.StepWeights
import AnabelianGeometry.Foundations.LFunctions.EulerProducts.Additivity
import AnabelianGeometry.Foundations.LFunctions.EulerProducts.Splitting

noncomputable section
set_option linter.unusedSectionVars false

namespace PadicSections
namespace G
namespace HR

open B FrattiniFrame

variable {p l n : ℕ} {K : Type} [Field K] {E : Type} [Group E] [TopologicalSpace E]
  [IsTopologicalGroup E] {π : E →* HE.GK K}

namespace MultisetEulerProduct

open SupportedGroupRingBracket BracketAtFixedPoints PointwiseUnitMultisets PointExtensionValues BracketSumWeights

theorem eulerP {F : Type} [Field F] (M : Multiset Fˣ) :
    EulerProductSignedSet.euler (Finsupp.mapDomain (fun a : Fˣ => (a : F)) ((M.map fun r => MonoidAlgebra.single r (1 : ℤ)).sum).coeff) =
      ((M.map fun r : Fˣ => EulerProductSignedSet.oneSubU (r : F)).prod)⁻¹ := by
  induction M using Multiset.induction_on with
  | empty => simp [EulerProductAdditivity.euler_zero]
  | cons r M ih =>
    rw [Multiset.map_cons, Multiset.sum_cons, MonoidAlgebra.coeff_add, Finsupp.mapDomain_add, EulerProductAdditivity.euler_add, ih,
      MonoidAlgebra.coeff_single, Finsupp.mapDomain_single, EulerProductAdditivity.euler_single, Multiset.map_cons,
      Multiset.prod_cons, mul_inv, zpow_neg, zpow_one]

theorem eulerM {F : Type} [Field F] (M : Multiset Fˣ) :
    ((EulerProductSignedSet.euler (Finsupp.mapDomain (fun a : Fˣ => (a : F))
        (-(M.map fun r => MonoidAlgebra.single r (1 : ℤ)).sum).coeff) : (PowerSeries F)ˣ) : PowerSeries F) =
      (M.map fun r : Fˣ => (1 - PowerSeries.C (r : F) * PowerSeries.X : PowerSeries F)).prod := by
  rw [MonoidAlgebra.coeff_neg, show Finsupp.mapDomain (fun a : Fˣ => (a : F))
      (-((M.map fun r => MonoidAlgebra.single r (1 : ℤ)).sum).coeff) =
      -Finsupp.mapDomain (fun a : Fˣ => (a : F)) ((M.map fun r => MonoidAlgebra.single r (1 : ℤ)).sum).coeff
      from map_neg (Finsupp.mapDomain.addMonoidHom _) _, EulerProductSplitting.euler_neg, eulerP, inv_inv,
    ← Units.coeHom_apply, map_multiset_prod, Multiset.map_map]
  congr 1

variable (X : ExponentCalculusContext p l n π)

variable {ι : Type}
  (H : ι → (s : {s // s ∈ X.PL}) → (Fin X.r₀ → HPlace (kF (K := K) p) (X.C.L s.1)) → X.C.L s.1)
  (rh : ι → KKs (l := l) X.b X.q' → ℕ)

end MultisetEulerProduct
end HR
end G
end PadicSections
