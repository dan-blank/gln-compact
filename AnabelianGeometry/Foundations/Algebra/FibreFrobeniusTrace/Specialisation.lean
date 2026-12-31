import Mathlib

noncomputable section

namespace PadicSections
namespace G
namespace FibPtsFib

open Polynomial

variable {A0 R : Type} [CommRing A0] [CommRing R] (η : A0 →+* R) (F : A0[X])

def fibreSpecialization : AdjoinRoot F →+* AdjoinRoot (F.map η) := AdjoinRoot.map η F (F.map η) dvd_rfl

theorem fibreSpecialization_of (c : A0) : fibreSpecialization η F (AdjoinRoot.of F c) = algebraMap R _ (η c) := by
  simp [fibreSpecialization, AdjoinRoot.algebraMap_eq]

variable (σ : AdjoinRoot F →+* AdjoinRoot F)
  (hσ : ∀ c, fibreSpecialization η F (σ (AdjoinRoot.of F c)) = fibreSpecialization η F (AdjoinRoot.of F c))

include hσ in
theorem aeval_fibreSpecialization_map_root_eq_zero : aeval (fibreSpecialization η F (σ (AdjoinRoot.root F))) (F.map η) = 0 := by
  rw [aeval_def, eval₂_map]
  have e : (algebraMap R (AdjoinRoot (F.map η))).comp η =
      ((fibreSpecialization η F).comp σ).comp (AdjoinRoot.of F) := by
    ext c
    simp only [RingHom.comp_apply, hσ c, fibreSpecialization_of]
  rw [e, ← RingHom.comp_apply (fibreSpecialization η F) σ, ← hom_eval₂, AdjoinRoot.eval₂_root, map_zero]

def phi : AdjoinRoot (F.map η) →ₐ[R] AdjoinRoot (F.map η) :=
  AdjoinRoot.liftAlgHom (F.map η) (Algebra.ofId R _) (fibreSpecialization η F (σ (AdjoinRoot.root F)))
    (by have := aeval_fibreSpecialization_map_root_eq_zero η F σ hσ; rwa [aeval_def] at this)

end FibPtsFib
end G
end PadicSections
