import ArtinConjecture.GaloisFields.PadicGroups.WhittakerModels.Uniqueness
import ArtinConjecture.GaloisFields.HeckeAlgebras.FlathDecomposition.LocalFixedSpaces
import Functoriality.SmallRank.AutomorphicForms.CuspFormVectors.LocalHeckeOperators
set_option autoImplicit false
open NumberField
noncomputable section
namespace ArtinGaloisProofs.WhittakerModelCyclic

theorem span_orbit {x : LocalCorrespondence.LF} {n : ℕ} (σ : LocalCorrespondence.Irr x n) {a' : σ.V} (h0 : a' ≠ 0) (a : σ.V) :
    a ∈ Submodule.span ℂ (Set.range fun g : x.G n => σ.π g a') := by
  let S : Submodule ℂ σ.V := Submodule.span ℂ (Set.range fun g : x.G n => σ.π g a')
  have hinv : ∀ h, ∀ ξ ∈ S, σ.π h ξ ∈ S := by
    intro h ξ hξ
    induction hξ using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨g, rfl⟩ := hy
      exact Submodule.subset_span ⟨h * g, by simp [map_mul, Module.End.mul_apply]⟩
    | zero => simp
    | add y z _ _ hy hz => rw [map_add]; exact S.add_mem hy hz
    | smul c y _ hy => rw [map_smul]; exact S.smul_mem c hy
  rcases (RegularReciprocity.WeilDeligneComparison₂.irred_of σ).2 S hinv with e | e
  · exfalso
    have : a' ∈ S := Submodule.subset_span ⟨1, by simp⟩
    rw [e] at this
    exact h0 ((Submodule.mem_bot ℂ).1 this)
  · show a ∈ S
    rw [e]; exact Submodule.mem_top

end ArtinGaloisProofs.WhittakerModelCyclic
