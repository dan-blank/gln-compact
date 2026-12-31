import Mathlib.Topology.Baire.Lemmas
set_option autoImplicit false

namespace ArtinAllFieldsProofs.RetractionTameTwist

theorem spreadA_eventually_residual {α : Type*} [TopologicalSpace α] {s : Set α} (ho : IsOpen s) (hd : Dense s) :
    ∀ᶠ x in residual α, x ∈ s :=
  residual_of_dense_open ho hd

end ArtinAllFieldsProofs.RetractionTameTwist
