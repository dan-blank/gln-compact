import ArtinConjecture.GaloisFields.Families.Slices.SlicesFromFactors
set_option autoImplicit false
open NumberField Matrix Filter Topology ArtinSoluble ArtinSoluble.Z ArtinSoluble.Ultra ArtinGalois.Z
open ArtinGalois.Fam (CanP)
open scoped Classical TensorProduct
noncomputable section
namespace ArtinGaloisProofs.SliceFieldSequenceReindex

theorem reidx (Q : ℕ → Prop) (hQ : ∀ᶠ m in (NatHyperfilter : Filter ℕ), Q m) :
    ∃ σ : ℕ → ℕ, (∀ m, Q (σ m)) ∧ ∀ᶠ m in (NatHyperfilter : Filter ℕ), σ m = m := by
  obtain ⟨m0, hm0⟩ := hQ.exists
  refine ⟨fun m => if Q m then m else m0, fun m => ?_, hQ.mono fun m hm => if_pos hm⟩
  by_cases h : Q m
  · simp only [if_pos h]; exact h
  · simp only [if_neg h]; exact hm0

end ArtinGaloisProofs.SliceFieldSequenceReindex
