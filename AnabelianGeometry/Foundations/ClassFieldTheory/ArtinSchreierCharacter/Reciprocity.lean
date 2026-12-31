import AnabelianGeometry.Foundations.Parts.Reca

noncomputable section
open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots₂

open FunctionFieldLFunctionRoots

variable {ka K : Type} [Field ka] [Field K] [Algebra ka K]
theorem asRecCut_zpow_sum {G ι : Type} [CommGroup G] (ζ : G) (s : Finset ι) (f : ι → ℤ) :
    ζ ^ (∑ i ∈ s, f i) = ∏ i ∈ s, ζ ^ f i := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.prod_insert ha, zpow_add, ih]

theorem galois_apply_eq_add_artinSchreierShift (p : ℕ) [Fact p.Prime] [CharP (HE.Cl K) p] (φ : K) (y : HE.Cl K)
    (hy : y ^ p - y = algebraMap K (HE.Cl K) φ) (g : HE.GK K) :
    g y = y + ((artinSchreierShift p φ y hy g).val : HE.Cl K) := by
  rw [artinSchreierShift_spec p φ y hy g]
  congr 1
  rw [← map_natCast (ZMod.castHom (dvd_refl p) (HE.Cl K)), ZMod.natCast_zmod_val]

end FunctionFieldLFunctionRoots₂
end G
end PadicSections
