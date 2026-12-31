import AnabelianGeometry.Foundations.FieldTheory.ConstantFieldExtension.Constants

noncomputable section

namespace PadicSections
namespace G

open HE

variable {K : Type} [Field K]

variable {p : ℕ} (E : IntermediateField K (Cl K)) [FiniteDimensional K E]

theorem map_mem_kSet (g : GK K) {x : Cl K} (hx : x ∈ kSet (K := K) p) :
    g x ∈ kSet (K := K) p := by
  obtain ⟨n, hn, h⟩ := hx
  exact ⟨n, hn, by rw [← map_pow, h]⟩

theorem map_mem_closureConstantField (g : GK K) {x : Cl K} (hx : x ∈ ClosureConstantField (K := K) p) :
    g x ∈ ClosureConstantField (K := K) p := by
  have : ClosureConstantField (K := K) p ≤ (ClosureConstantField (K := K) p).comap (g : Cl K →+* Cl K) :=
    Subfield.closure_le.2 fun y hy => Subfield.subset_closure (map_mem_kSet g hy)
  exact this hx

end G
end PadicSections

end
