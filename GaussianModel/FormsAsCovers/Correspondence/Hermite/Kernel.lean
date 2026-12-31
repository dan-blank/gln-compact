import GaussianModel.Foundations.Flow.HaarVolume

namespace FormsAsCovers.Close.Hermite
open GaussianFoundations

variable {Z : Flow} {X : Type*} {f : Z → X}

def kernel (f : Z → X) : Subgroup Z where
  carrier := {g | ∀ a b, f (a * g * b) = f (a * b)}
  one_mem' := by simp
  mul_mem' {g _} h k a b := by rw [← mul_assoc, k, h]
  inv_mem' {g} h a b := by simpa using (h (a * g⁻¹) b).symm

theorem mem_kernel {g : Z} : g ∈ kernel f ↔ ∀ a b, f (a * g * b) = f (a * b) := .rfl

instance : (kernel f).Normal := ⟨fun _ h g a b => by simpa [mul_assoc] using h (a * g) (g⁻¹ * b)⟩

end FormsAsCovers.Close.Hermite
