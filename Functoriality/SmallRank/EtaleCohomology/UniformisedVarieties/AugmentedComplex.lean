import Functoriality.SmallRank.EtaleCohomology.UniformisedVarieties.Sheaves
import Functoriality.SmallRank.EtaleCohomology.Foundations.ArrowCalculus
open CategoryTheory Limits AlgebraicGeometry Opposite EtaleCohomologyTheory
noncomputable section
namespace UniformisedCohomology
namespace AugmentedSheafComplex
open SheafMapCohomologyBijective
variable {Λ : Type} [CommRing Λ] {T : Type} [TopologicalSpace T]

variable (Λ T) in
structure Aug where
  Q : ℕ → Sh Λ (SpecContinuousFunctions T)
  D : ∀ k, Q (k + 1) ⟶ Q k
  DD : ∀ k, D (k + 1) ≫ D k = 0
  ex : ∀ (t : T) k, ((ShortComplex.mk _ _ (DD k)).map (pb Λ (evalPoint t))).Exact
  ep : ∀ t : T, Epi ((pb Λ (evalPoint t)).map (D 0))

variable (X : Aug Λ T)

abbrev Zs (k : ℕ) : Sh Λ (SpecContinuousFunctions T) := kernel (X.D k)
abbrev ImageSheaf (k : ℕ) : Sh Λ (SpecContinuousFunctions T) := image (X.D k)

set_option synthInstance.maxHeartbeats 400000 in
instance epi_sheaf_factorThruImage {A B : Sh Λ (SpecContinuousFunctions T)} (e : A ⟶ B) : Epi (factorThruImage e) := inferInstance

theorem im_D (k : ℕ) : image.ι (X.D (k + 1)) ≫ X.D k = 0 := by
  rw [← cancel_epi (factorThruImage (X.D (k + 1))), image.fac_assoc, comp_zero, X.DD]

def imageToSyzygy (k : ℕ) : ImageSheaf X (k + 1) ⟶ Zs X k := kernel.lift _ (image.ι (X.D (k + 1))) (im_D X k)

instance (k : ℕ) : Mono (imageToSyzygy X k) := mono_of_mono_fac (kernel.lift_ι _ _ _)

theorem epi_map_lift {Y Z : SmallScheme₂} (F : Y ⟶ Z) {P' P Q : Sh Λ Z} (f : P' ⟶ P) (g : P ⟶ Q) (w : f ≫ g = 0)
    (j : image f ⟶ kernel g) (hj : j ≫ kernel.ι g = image.ι f) (h : ((ShortComplex.mk f g w).map (pb Λ F)).Exact) :
    Epi ((pb Λ F).map j) := by
  have e := (ShortComplex.exact_iff_epi_kernel_lift _).1 h
  have hl : kernel.lift g f w = factorThruImage f ≫ j := by
    rw [← cancel_mono (kernel.ι g), kernel.lift_ι, Category.assoc, hj, image.fac]
  have e2 : (pb Λ F).map (kernel.lift g f w) ≫ kernelComparison g (pb Λ F) = kernel.lift _ _ _ :=
    map_lift_kernelComparison g (pb Λ F) w
  rw [hl, Functor.map_comp, Category.assoc] at e2
  have : Epi ((pb Λ F).map (factorThruImage f) ≫ (pb Λ F).map j ≫ kernelComparison g (pb Λ F)) := by
    rw [e2]; exact e
  have := epi_of_epi_fac (f := (pb Λ F).map (factorThruImage f))
    (g := (pb Λ F).map j ≫ kernelComparison g (pb Λ F)) rfl
  exact (epi_comp_iff_of_isIso _ _).1 this

variable [CHaus T]

end AugmentedSheafComplex
end UniformisedCohomology
