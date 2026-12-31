import Mathlib
import AnabelianGeometry.Foundations.Algebra.FrobeniusModels.ConstructionRings

noncomputable section

namespace PadicSections
namespace G
namespace PsiFc

open Polynomial KummerReductionSourceData TruncatedWittModel StableImageTrace WittFunctionFieldModel

theorem psi_eq {A : Type} [CommRing A] {q : ℕ} [NeZero q] (D : PsiSemilinearData.Dat A q) (b : Fin q → A) :
    PsiSemilinearData.psi D (∑ i, D.si (b i) * D.y ^ (i : ℕ)) = b ⟨0, Nat.pos_of_ne_zero (NeZero.ne q)⟩ := by
  unfold PsiSemilinearData.psi
  have : (∑ i, D.si (b i) * D.y ^ (i : ℕ)) = (fun b : Fin q → A => ∑ i, D.si (b i) * D.y ^ (i : ℕ)) b := rfl
  rw [this, Equiv.ofBijective_symm_apply_apply]

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] (om : TeichmullerMapData k p) {q : ℕ} [NeZero q]
  {Fs : Finset k} {Fb : Polynomial (Polynomial k)}

end PsiFc
end G
end PadicSections
