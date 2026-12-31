import ArtinConjecture.SolubleLayers.FittingIdeals.Complexes.Defs
import ArtinConjecture.SolubleLayers.Algebra.Presentations.FittingIdealRelations
import ArtinConjecture.SolubleLayers.SelmerGroups.Representations.MatrixRepresentation

namespace ArtinSoluble.R

open TensorProduct LinearMap

variable {A G ι E E' : Type} [CommRing A] [Group G] [Preorder ι] [AddCommGroup E] [Module A E] [AddCommGroup E']
  [Module A E']

namespace Main

variable (A E) in
noncomputable def col (n : ℕ) : (Fin n → A) ⊗[A] E ≃ₗ[A] (Fin n → E) :=
  (TensorProduct.comm A _ E).trans (piScalarRight A A E (Fin n))

@[simp] theorem col_tmul {n : ℕ} (a : Fin n → A) (e : E) : col A E n (a ⊗ₜ e) = fun i => a i • e := by
  simp [col]

theorem col_symm {n : ℕ} (x : Fin n → E) : (col A E n).symm x = ∑ i, Pi.single i 1 ⊗ₜ x i := by
  rw [LinearEquiv.symm_apply_eq]; ext; simp [Pi.single_apply]

end Main

namespace Cplx.Matrix

open Main

variable {S : Cplx A G ι} {L : ι} (M : S.Matrix L)

abbrev dMat := toMatrix' M.d

abbrev gMat (g : G) := toMatrix' (M.g1 g)

abbrev rels {R : Type} [CommRing R] (φ : A →+* R) (η : G → R) := RelFitting.twistRels φ M.dMat M.gMat η

abbrev fittT {R : Type} [CommRing R] (φ : A →+* R) (η : G → R) : Ideal R := RelFitting.minorIdeal (M.rels φ η)

noncomputable def cyc (x : Fin M.n1 → E) : S.C1.obj L ⊗[A] E := M.a1.rTensor E ((col A E _).symm x)

theorem cyc_eq (x : Fin M.n1 → E) : M.cyc x = ∑ i, M.a1 (Pi.single i 1) ⊗ₜ x i := by
  simp [cyc, col_symm]

theorem lTensor_cyc (f : E →ₗ[A] E') (x : Fin M.n1 → E) : f.lTensor _ (M.cyc x) = M.cyc (f ∘ x) := by
  simp [cyc_eq]

variable {x : Fin M.n1 → E}

end Cplx.Matrix

end ArtinSoluble.R
