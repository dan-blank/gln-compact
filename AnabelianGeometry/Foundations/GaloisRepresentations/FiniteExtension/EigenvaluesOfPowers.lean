import Mathlib
import AnabelianGeometry.Foundations.GaloisRepresentations.FiniteExtension.RootsOfUnity

noncomputable section

namespace PadicSections
namespace G
namespace MatrixPowerEigenvalues

open Polynomial Matrix CharpolyRootsOfUnityProduct RootsOfUnityModPrimePower HR

variable {N : Type} [Field N] {n : ℕ} (ι : Qb →+* AlgebraicClosure N)

theorem exists_multiset_map_eq_of_forall_exists {α β : Type} (f : α → β) (B : Multiset β) (h : ∀ b ∈ B, ∃ a, f a = b) :
    ∃ A : Multiset α, A.map f = B := by
  induction B using Multiset.induction_on with
  | empty => exact ⟨0, rfl⟩
  | cons b B ih =>
    obtain ⟨a, ha⟩ := h b (Multiset.mem_cons_self b B)
    obtain ⟨A, hA⟩ := ih fun x hx => h x (Multiset.mem_cons_of_mem hx)
    exact ⟨a ::ₘ A, by rw [Multiset.map_cons, ha, hA]⟩

end MatrixPowerEigenvalues
end G
end PadicSections
