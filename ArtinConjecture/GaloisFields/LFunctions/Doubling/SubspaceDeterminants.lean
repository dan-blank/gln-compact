import Reciprocity.RegularWeight.PadicGroups.LocalLanglands.Statement
import ArtinConjecture.GaloisFields.GaloisRepresentations.WeilDeligne.IrreducibleFiniteImage
set_option autoImplicit false
open Matrix LocalCorrespondence
noncomputable section
namespace ArtinGaloisProofs.SubspaceDeterminants
variable {n : ℕ}

abbrev Stab (A : LocalCorrespondence.Mat n) (S : Submodule ℂ (Fin n → ℂ)) : Prop := ∀ a ∈ S, A.mulVecLin a ∈ S

lemma detOn_def {A : LocalCorrespondence.Mat n} {S : Submodule ℂ (Fin n → ℂ)} (h : Stab A S) :
    detOn A S = LinearMap.det (A.mulVecLin.restrict h) := dif_pos h

lemma stab_smul {A : LocalCorrespondence.Mat n} {S : Submodule ℂ (Fin n → ℂ)} (h : Stab A S) (c : ℂ) : Stab (c • A) S := fun a ha => by
  simpa [Matrix.smul_mulVec] using S.smul_mem c (h a ha)

lemma detOn_conj {A A' : LocalCorrespondence.Mat n} (X : GL (Fin n) ℂ) (h : A' * X.val = X.val * A) {S : Submodule ℂ (Fin n → ℂ)}
    (hA : Stab A S) : detOn A' (S.map X.val.mulVecLin) = detOn A S := by
  have hX : Function.Injective X.val.mulVecLin := Matrix.mulVec_injective_iff_isUnit.2 X.isUnit
  have e : ∀ a, A'.mulVecLin (X.val.mulVecLin a) = X.val.mulVecLin (A.mulVecLin a) := fun a => by
    simp [Matrix.mulVec_mulVec, h]
  have hA' : Stab A' (S.map X.val.mulVecLin) := by
    rintro _ ⟨a, ha, rfl⟩
    exact ⟨_, hA a ha, (e a).symm⟩
  rw [detOn_def hA, detOn_def hA', ← LinearMap.det_conj (A.mulVecLin.restrict hA)
    (Submodule.equivMapOfInjective _ hX S)]
  congr 1
  refine LinearMap.ext fun b => ?_
  obtain ⟨a, rfl⟩ := (Submodule.equivMapOfInjective _ hX S).surjective b
  refine Subtype.ext ?_
  simp [Matrix.mulVec_mulVec, h]

end ArtinGaloisProofs.SubspaceDeterminants
