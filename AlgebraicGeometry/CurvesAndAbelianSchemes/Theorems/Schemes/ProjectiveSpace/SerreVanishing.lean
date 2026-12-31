import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.ProjectiveSpace.TwistModuleFinitelyGenerated
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.ProjectiveSpaceCech.SerreVanishing
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.ProjectiveSpaceCech.CohomologyOfSaturatedMap
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.HomologicalAlgebra.ModuleComplexes.CohomologyOfIsomorphicComplexes
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.CechFiniteness.StructureSheafProjective
section
namespace FermatProofs.S_AlgebraicGeometry_ProjSpace_exists_sec_shift_twistGradedModule_equiv

set_option autoImplicit false

universe u

p2m_open "CategoryTheory AlgebraicGeometry FermatProofs.S_AlgebraicGeometry_ProjSpace_exists_sec_shift_twistGradedModule_equiv.AlgebraicGeometry"

attribute [local instance] MvPolynomial.gradedAlgebra

set_option maxHeartbeats 6400000
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

noncomputable section

noncomputable section

open CategoryTheory Opposite MvPolynomial HomogeneousLocalization TopologicalSpace

namespace AlgebraicGeometry
p2m_export "AlgebraicGeometry" "Scheme.mem_basicOpen Scheme.basicOpen_res Surjective Scheme.preimage_basicOpen Spec Scheme Proj.mem_basicOpen Proj Proj.stalkIso' Proj.basicOpen Proj.basicOpen_mul Scheme.basicOpen_mul IsAffineOpen IsAffineHom Proj.awayToSection Scheme.basicOpen_le ProjectiveSpectrum.Proj.awayToSection_germ ProjSpace.X_mem_one Scheme.TwoAffineOpenCover Scheme.TwoAffineOpenCover.algebraOfHom ProjSpace.pullbackChart ProjSpace.twistObj ProjSpace.twistRes ProjSpace.twistGradedModule"
namespace ProjSpace
p2m_export "AlgebraicGeometry.ProjSpace" "π X_mem_one ratio map pullbackChart frameUnit restrictFun TwistCompatible restrictFun_restrictFun restrictFun_irrel restrictFun_refl restrictFun_algebraMap' twistObj twistObj.smul_val twistObj.algebraMap_smul twistRes twist pullbackOverlap pullbackOverlap_eq_inf frameUnit_cocycle frameUnit_self twistObj.add_val twistObj.zero_val twist_res_val twistFam twistGradedModule isAffineOpen_pullbackChart isAffineOpen_pullbackOverlap twistObj.ext"
namespace TwistGradedModuleSections
p2m_open "AlgebraicGeometry.ProjSpace AlgebraicGeometry"

attribute [local instance] MvPolynomial.gradedAlgebra

variable {A : Type u} [CommRing A] {N : ℕ} {X : Scheme.{u}}
  (φ : X ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) A))

local notation "𝒜" => MvPolynomial.homogeneousSubmodule (Fin (N + 1)) A

end AlgebraicGeometry.ProjSpace.TwistGradedModuleSections

end

noncomputable section

open CategoryTheory Opposite MvPolynomial HomogeneousLocalization TopologicalSpace

namespace AlgebraicGeometry
p2m_export "AlgebraicGeometry" "Scheme.mem_basicOpen Scheme.basicOpen_res Surjective Scheme.preimage_basicOpen Spec Scheme Proj.mem_basicOpen Proj Proj.stalkIso' Proj.basicOpen Proj.basicOpen_mul Scheme.basicOpen_mul IsAffineOpen IsAffineHom Proj.awayToSection Scheme.basicOpen_le ProjectiveSpectrum.Proj.awayToSection_germ ProjSpace.X_mem_one Scheme.TwoAffineOpenCover Scheme.TwoAffineOpenCover.algebraOfHom ProjSpace.pullbackChart ProjSpace.twistObj ProjSpace.twistRes ProjSpace.twistGradedModule"
namespace ProjSpace
p2m_export "AlgebraicGeometry.ProjSpace" "π X_mem_one ratio map pullbackChart frameUnit restrictFun TwistCompatible restrictFun_restrictFun restrictFun_irrel restrictFun_refl restrictFun_algebraMap' twistObj twistObj.smul_val twistObj.algebraMap_smul twistRes twist pullbackOverlap pullbackOverlap_eq_inf frameUnit_cocycle frameUnit_self twistObj.add_val twistObj.zero_val twist_res_val twistFam twistGradedModule isAffineOpen_pullbackChart isAffineOpen_pullbackOverlap twistObj.ext"
namespace TwistGradedModuleSections
p2m_open "AlgebraicGeometry.ProjSpace AlgebraicGeometry"

attribute [local instance] MvPolynomial.gradedAlgebra

variable {A : Type u} [CommRing A] {N : ℕ} {X : Scheme.{u}}
  (φ : X ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) A)) (π : X ⟶ Spec (.of A)) (m : ℕ)

end AlgebraicGeometry.ProjSpace.TwistGradedModuleSections

end

noncomputable section

open CategoryTheory Opposite MvPolynomial HomogeneousLocalization TopologicalSpace

namespace AlgebraicGeometry
p2m_export "AlgebraicGeometry" "Scheme.mem_basicOpen Scheme.basicOpen_res Surjective Scheme.preimage_basicOpen Spec Scheme Proj.mem_basicOpen Proj Proj.stalkIso' Proj.basicOpen Proj.basicOpen_mul Scheme.basicOpen_mul IsAffineOpen IsAffineHom Proj.awayToSection Scheme.basicOpen_le ProjectiveSpectrum.Proj.awayToSection_germ ProjSpace.X_mem_one Scheme.TwoAffineOpenCover Scheme.TwoAffineOpenCover.algebraOfHom ProjSpace.pullbackChart ProjSpace.twistObj ProjSpace.twistRes ProjSpace.twistGradedModule"
namespace ProjSpace
p2m_export "AlgebraicGeometry.ProjSpace" "π X_mem_one ratio map pullbackChart frameUnit restrictFun TwistCompatible restrictFun_restrictFun restrictFun_irrel restrictFun_refl restrictFun_algebraMap' twistObj twistObj.smul_val twistObj.algebraMap_smul twistRes twist pullbackOverlap pullbackOverlap_eq_inf frameUnit_cocycle frameUnit_self twistObj.add_val twistObj.zero_val twist_res_val twistFam twistGradedModule isAffineOpen_pullbackChart isAffineOpen_pullbackOverlap twistObj.ext"
namespace TwistGradedModuleSections
p2m_open "AlgebraicGeometry.ProjSpace AlgebraicGeometry"

attribute [local instance] MvPolynomial.gradedAlgebra

variable {A : Type u} [CommRing A] {N : ℕ} {X : Scheme.{u}}
  (φ : X ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) A))

open FermatProofs.S_AlgebraicGeometry_ProjSpace_exists_isFG_hom_injective_saturated_twistGradedModule.AlgebraicGeometry.ProjSpace.TwistGradedModuleSections (interI interI_le)
theorem interI_anti {I J : Finset (Fin (N + 1))} (h : I ⊆ J) : interI φ J ≤ interI φ I :=
  le_iInf fun _ => le_iInf fun hi => interI_le φ (h hi)

end AlgebraicGeometry.ProjSpace.TwistGradedModuleSections

end

noncomputable section

open CategoryTheory Opposite MvPolynomial HomogeneousLocalization TopologicalSpace

namespace AlgebraicGeometry
p2m_export "AlgebraicGeometry" "Scheme.mem_basicOpen Scheme.basicOpen_res Surjective Scheme.preimage_basicOpen Spec Scheme Proj.mem_basicOpen Proj Proj.stalkIso' Proj.basicOpen Proj.basicOpen_mul Scheme.basicOpen_mul IsAffineOpen IsAffineHom Proj.awayToSection Scheme.basicOpen_le ProjectiveSpectrum.Proj.awayToSection_germ ProjSpace.X_mem_one Scheme.TwoAffineOpenCover Scheme.TwoAffineOpenCover.algebraOfHom ProjSpace.pullbackChart ProjSpace.twistObj ProjSpace.twistRes ProjSpace.twistGradedModule"
namespace ProjSpace
p2m_export "AlgebraicGeometry.ProjSpace" "π X_mem_one ratio map pullbackChart frameUnit restrictFun TwistCompatible restrictFun_restrictFun restrictFun_irrel restrictFun_refl restrictFun_algebraMap' twistObj twistObj.smul_val twistObj.algebraMap_smul twistRes twist pullbackOverlap pullbackOverlap_eq_inf frameUnit_cocycle frameUnit_self twistObj.add_val twistObj.zero_val twist_res_val twistFam twistGradedModule isAffineOpen_pullbackChart isAffineOpen_pullbackOverlap twistObj.ext"
namespace TwistGradedModuleSections
p2m_open "AlgebraicGeometry.ProjSpace AlgebraicGeometry"

attribute [local instance] MvPolynomial.gradedAlgebra

variable {A : Type u} [CommRing A] {N : ℕ} {X : Scheme.{u}}
  (φ : X ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) A)) (π : X ⟶ Spec (.of A))

end AlgebraicGeometry.ProjSpace.TwistGradedModuleSections

end

noncomputable section

open CategoryTheory Opposite MvPolynomial HomogeneousLocalization TopologicalSpace

namespace AlgebraicGeometry
p2m_export "AlgebraicGeometry" "Scheme.mem_basicOpen Scheme.basicOpen_res Surjective Scheme.preimage_basicOpen Spec Scheme Proj.mem_basicOpen Proj Proj.stalkIso' Proj.basicOpen Proj.basicOpen_mul Scheme.basicOpen_mul IsAffineOpen IsAffineHom Proj.awayToSection Scheme.basicOpen_le ProjectiveSpectrum.Proj.awayToSection_germ ProjSpace.X_mem_one Scheme.TwoAffineOpenCover Scheme.TwoAffineOpenCover.algebraOfHom ProjSpace.pullbackChart ProjSpace.twistObj ProjSpace.twistRes ProjSpace.twistGradedModule"
namespace ProjSpace
p2m_export "AlgebraicGeometry.ProjSpace" "π X_mem_one ratio map pullbackChart frameUnit restrictFun TwistCompatible restrictFun_restrictFun restrictFun_irrel restrictFun_refl restrictFun_algebraMap' twistObj twistObj.smul_val twistObj.algebraMap_smul twistRes twist pullbackOverlap pullbackOverlap_eq_inf frameUnit_cocycle frameUnit_self twistObj.add_val twistObj.zero_val twist_res_val twistFam twistGradedModule isAffineOpen_pullbackChart isAffineOpen_pullbackOverlap twistObj.ext"
namespace TwistGradedModuleSections
p2m_open "AlgebraicGeometry.ProjSpace AlgebraicGeometry"

attribute [local instance] MvPolynomial.gradedAlgebra

variable {A : Type u} [CommRing A] {N : ℕ} {X : Scheme.{u}}
  (φ : X ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) A)) (π : X ⟶ Spec (.of A)) (m : ℕ)

end AlgebraicGeometry.ProjSpace.TwistGradedModuleSections

end

noncomputable section

open CategoryTheory Opposite MvPolynomial HomogeneousLocalization TopologicalSpace

namespace AlgebraicGeometry
p2m_export "AlgebraicGeometry" "Scheme.mem_basicOpen Scheme.basicOpen_res Surjective Scheme.preimage_basicOpen Spec Scheme Proj.mem_basicOpen Proj Proj.stalkIso' Proj.basicOpen Proj.basicOpen_mul Scheme.basicOpen_mul IsAffineOpen IsAffineHom Proj.awayToSection Scheme.basicOpen_le ProjectiveSpectrum.Proj.awayToSection_germ ProjSpace.X_mem_one Scheme.TwoAffineOpenCover Scheme.TwoAffineOpenCover.algebraOfHom ProjSpace.pullbackChart ProjSpace.twistObj ProjSpace.twistRes ProjSpace.twistGradedModule"
namespace ProjSpace
p2m_export "AlgebraicGeometry.ProjSpace" "π X_mem_one ratio map pullbackChart frameUnit restrictFun TwistCompatible restrictFun_restrictFun restrictFun_irrel restrictFun_refl restrictFun_algebraMap' twistObj twistObj.smul_val twistObj.algebraMap_smul twistRes twist pullbackOverlap pullbackOverlap_eq_inf frameUnit_cocycle frameUnit_self twistObj.add_val twistObj.zero_val twist_res_val twistFam twistGradedModule isAffineOpen_pullbackChart isAffineOpen_pullbackOverlap twistObj.ext"
namespace TwistGradedModuleSections
p2m_open "AlgebraicGeometry.ProjSpace AlgebraicGeometry"

attribute [local instance] MvPolynomial.gradedAlgebra

variable {A : Type u} [CommRing A] {N : ℕ} {X : Scheme.{u}}
  (φ : X ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) A)) (π : X ⟶ Spec (.of A)) (m : ℕ)

end AlgebraicGeometry.ProjSpace.TwistGradedModuleSections

end

noncomputable section

open CategoryTheory Opposite MvPolynomial HomogeneousLocalization TopologicalSpace

namespace AlgebraicGeometry
p2m_export "AlgebraicGeometry" "Scheme.mem_basicOpen Scheme.basicOpen_res Surjective Scheme.preimage_basicOpen Spec Scheme Proj.mem_basicOpen Proj Proj.stalkIso' Proj.basicOpen Proj.basicOpen_mul Scheme.basicOpen_mul IsAffineOpen IsAffineHom Proj.awayToSection Scheme.basicOpen_le ProjectiveSpectrum.Proj.awayToSection_germ ProjSpace.X_mem_one Scheme.TwoAffineOpenCover Scheme.TwoAffineOpenCover.algebraOfHom ProjSpace.pullbackChart ProjSpace.twistObj ProjSpace.twistRes ProjSpace.twistGradedModule"
namespace ProjSpace
p2m_export "AlgebraicGeometry.ProjSpace" "π X_mem_one ratio map pullbackChart frameUnit restrictFun TwistCompatible restrictFun_restrictFun restrictFun_irrel restrictFun_refl restrictFun_algebraMap' twistObj twistObj.smul_val twistObj.algebraMap_smul twistRes twist pullbackOverlap pullbackOverlap_eq_inf frameUnit_cocycle frameUnit_self twistObj.add_val twistObj.zero_val twist_res_val twistFam twistGradedModule isAffineOpen_pullbackChart isAffineOpen_pullbackOverlap twistObj.ext"
namespace TwistGradedModuleSections
p2m_open "AlgebraicGeometry.ProjSpace AlgebraicGeometry"

attribute [local instance] MvPolynomial.gradedAlgebra

variable {A : Type u} [CommRing A] {N : ℕ} {X : Scheme.{u}}
  (φ : X ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) A)) (π : X ⟶ Spec (.of A)) (m : ℕ)

end AlgebraicGeometry.ProjSpace.TwistGradedModuleSections

end

noncomputable section

open CategoryTheory Opposite MvPolynomial HomogeneousLocalization TopologicalSpace

namespace AlgebraicGeometry
p2m_export "AlgebraicGeometry" "Scheme.mem_basicOpen Scheme.basicOpen_res Surjective Scheme.preimage_basicOpen Spec Scheme Proj.mem_basicOpen Proj Proj.stalkIso' Proj.basicOpen Proj.basicOpen_mul Scheme.basicOpen_mul IsAffineOpen IsAffineHom Proj.awayToSection Scheme.basicOpen_le ProjectiveSpectrum.Proj.awayToSection_germ ProjSpace.X_mem_one Scheme.TwoAffineOpenCover Scheme.TwoAffineOpenCover.algebraOfHom ProjSpace.pullbackChart ProjSpace.twistObj ProjSpace.twistRes ProjSpace.twistGradedModule"
namespace ProjSpace
p2m_export "AlgebraicGeometry.ProjSpace" "π X_mem_one ratio map pullbackChart frameUnit restrictFun TwistCompatible restrictFun_restrictFun restrictFun_irrel restrictFun_refl restrictFun_algebraMap' twistObj twistObj.smul_val twistObj.algebraMap_smul twistRes twist pullbackOverlap pullbackOverlap_eq_inf frameUnit_cocycle frameUnit_self twistObj.add_val twistObj.zero_val twist_res_val twistFam twistGradedModule isAffineOpen_pullbackChart isAffineOpen_pullbackOverlap twistObj.ext"
namespace TwistGradedModuleSections
p2m_open "AlgebraicGeometry.ProjSpace AlgebraicGeometry"

attribute [local instance] MvPolynomial.gradedAlgebra

variable {A : Type u} [CommRing A] {N : ℕ} {X : Scheme.{u}}
  (φ : X ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) A)) (π : X ⟶ Spec (.of A)) (m : ℕ)

end AlgebraicGeometry.ProjSpace.TwistGradedModuleSections

namespace AlgebraicGeometry
p2m_export "AlgebraicGeometry" "Scheme.mem_basicOpen Scheme.basicOpen_res Surjective Scheme.preimage_basicOpen Spec Scheme Proj.mem_basicOpen Proj Proj.stalkIso' Proj.basicOpen Proj.basicOpen_mul Scheme.basicOpen_mul IsAffineOpen IsAffineHom Proj.awayToSection Scheme.basicOpen_le ProjectiveSpectrum.Proj.awayToSection_germ ProjSpace.X_mem_one Scheme.TwoAffineOpenCover Scheme.TwoAffineOpenCover.algebraOfHom ProjSpace.pullbackChart ProjSpace.twistObj ProjSpace.twistRes ProjSpace.twistGradedModule"
namespace ProjSpace
p2m_export "AlgebraicGeometry.ProjSpace" "π X_mem_one ratio map pullbackChart frameUnit restrictFun TwistCompatible restrictFun_restrictFun restrictFun_irrel restrictFun_refl restrictFun_algebraMap' twistObj twistObj.smul_val twistObj.algebraMap_smul twistRes twist pullbackOverlap pullbackOverlap_eq_inf frameUnit_cocycle frameUnit_self twistObj.add_val twistObj.zero_val twist_res_val twistFam twistGradedModule isAffineOpen_pullbackChart isAffineOpen_pullbackOverlap twistObj.ext"
namespace TwistGradedModuleSections
p2m_open "AlgebraicGeometry.ProjSpace AlgebraicGeometry"

attribute [local instance] MvPolynomial.gradedAlgebra

variable {A : Type u} [CommRing A] {N : ℕ} {X : Scheme.{u}}
  (φ : X ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) A)) (π : X ⟶ Spec (.of A)) (m : ℕ)

end AlgebraicGeometry.ProjSpace.TwistGradedModuleSections

end

noncomputable section

open CategoryTheory Opposite MvPolynomial HomogeneousLocalization TopologicalSpace

namespace AlgebraicGeometry
p2m_export "AlgebraicGeometry" "Scheme.mem_basicOpen Scheme.basicOpen_res Surjective Scheme.preimage_basicOpen Spec Scheme Proj.mem_basicOpen Proj Proj.stalkIso' Proj.basicOpen Proj.basicOpen_mul Scheme.basicOpen_mul IsAffineOpen IsAffineHom Proj.awayToSection Scheme.basicOpen_le ProjectiveSpectrum.Proj.awayToSection_germ ProjSpace.X_mem_one Scheme.TwoAffineOpenCover Scheme.TwoAffineOpenCover.algebraOfHom ProjSpace.pullbackChart ProjSpace.twistObj ProjSpace.twistRes ProjSpace.twistGradedModule"
namespace ProjSpace
p2m_export "AlgebraicGeometry.ProjSpace" "π X_mem_one ratio map pullbackChart frameUnit restrictFun TwistCompatible restrictFun_restrictFun restrictFun_irrel restrictFun_refl restrictFun_algebraMap' twistObj twistObj.smul_val twistObj.algebraMap_smul twistRes twist pullbackOverlap pullbackOverlap_eq_inf frameUnit_cocycle frameUnit_self twistObj.add_val twistObj.zero_val twist_res_val twistFam twistGradedModule isAffineOpen_pullbackChart isAffineOpen_pullbackOverlap twistObj.ext"
namespace TwistGradedModuleSections
p2m_open "AlgebraicGeometry.ProjSpace AlgebraicGeometry"

attribute [local instance] MvPolynomial.gradedAlgebra

variable {A : Type u} [CommRing A] {N : ℕ} {X : Scheme.{u}}
  (φ : X ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) A)) (π : X ⟶ Spec (.of A)) (m : ℕ)

end AlgebraicGeometry.ProjSpace.TwistGradedModuleSections

namespace AlgebraicGeometry
p2m_export "AlgebraicGeometry" "Scheme.mem_basicOpen Scheme.basicOpen_res Surjective Scheme.preimage_basicOpen Spec Scheme Proj.mem_basicOpen Proj Proj.stalkIso' Proj.basicOpen Proj.basicOpen_mul Scheme.basicOpen_mul IsAffineOpen IsAffineHom Proj.awayToSection Scheme.basicOpen_le ProjectiveSpectrum.Proj.awayToSection_germ ProjSpace.X_mem_one Scheme.TwoAffineOpenCover Scheme.TwoAffineOpenCover.algebraOfHom ProjSpace.pullbackChart ProjSpace.twistObj ProjSpace.twistRes ProjSpace.twistGradedModule"
namespace ProjSpace
p2m_export "AlgebraicGeometry.ProjSpace" "π X_mem_one ratio map pullbackChart frameUnit restrictFun TwistCompatible restrictFun_restrictFun restrictFun_irrel restrictFun_refl restrictFun_algebraMap' twistObj twistObj.smul_val twistObj.algebraMap_smul twistRes twist pullbackOverlap pullbackOverlap_eq_inf frameUnit_cocycle frameUnit_self twistObj.add_val twistObj.zero_val twist_res_val twistFam twistGradedModule isAffineOpen_pullbackChart isAffineOpen_pullbackOverlap twistObj.ext"
namespace TwistGradedModuleSections
p2m_open "AlgebraicGeometry.ProjSpace AlgebraicGeometry"

attribute [local instance] MvPolynomial.gradedAlgebra

variable {A : Type u} [CommRing A] {N : ℕ} {X : Scheme.{u}}
  (φ : X ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) A)) (π : X ⟶ Spec (.of A)) (m : ℕ)

end AlgebraicGeometry.ProjSpace.TwistGradedModuleSections

namespace AlgebraicGeometry
p2m_export "AlgebraicGeometry" "Scheme.mem_basicOpen Scheme.basicOpen_res Surjective Scheme.preimage_basicOpen Spec Scheme Proj.mem_basicOpen Proj Proj.stalkIso' Proj.basicOpen Proj.basicOpen_mul Scheme.basicOpen_mul IsAffineOpen IsAffineHom Proj.awayToSection Scheme.basicOpen_le ProjectiveSpectrum.Proj.awayToSection_germ ProjSpace.X_mem_one Scheme.TwoAffineOpenCover Scheme.TwoAffineOpenCover.algebraOfHom ProjSpace.pullbackChart ProjSpace.twistObj ProjSpace.twistRes ProjSpace.twistGradedModule"
namespace ProjSpace
p2m_export "AlgebraicGeometry.ProjSpace" "π X_mem_one ratio map pullbackChart frameUnit restrictFun TwistCompatible restrictFun_restrictFun restrictFun_irrel restrictFun_refl restrictFun_algebraMap' twistObj twistObj.smul_val twistObj.algebraMap_smul twistRes twist pullbackOverlap pullbackOverlap_eq_inf frameUnit_cocycle frameUnit_self twistObj.add_val twistObj.zero_val twist_res_val twistFam twistGradedModule isAffineOpen_pullbackChart isAffineOpen_pullbackOverlap twistObj.ext"
namespace TwistGradedModuleSections
p2m_open "AlgebraicGeometry.ProjSpace AlgebraicGeometry"

attribute [local instance] MvPolynomial.gradedAlgebra

variable {A : Type u} [CommRing A] {N : ℕ} {X : Scheme.{u}}
  (φ : X ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) A)) (π : X ⟶ Spec (.of A)) (m : ℕ)

section Surj4

variable [IsAffineHom φ] {I : Finset (Fin (N + 1))} {i₀ : Fin (N + 1)} (hi₀ : i₀ ∈ I)
include hi₀

open FermatProofs.S_AlgebraicGeometry_ProjSpace_exists_isFG_hom_injective_saturated_twistGradedModule.AlgebraicGeometry.ProjSpace.TwistGradedModuleSections (Psi Psi_injective Psi_surjective)
theorem Psi_bijective : Function.Bijective (Psi φ π m hi₀ (I := I)) :=
  ⟨Psi_injective φ π m hi₀, Psi_surjective φ π m hi₀⟩

end Surj4

end AlgebraicGeometry.ProjSpace.TwistGradedModuleSections

end

noncomputable section

open CategoryTheory Opposite MvPolynomial HomogeneousLocalization TopologicalSpace

namespace AlgebraicGeometry
p2m_export "AlgebraicGeometry" "Scheme.mem_basicOpen Scheme.basicOpen_res Surjective Scheme.preimage_basicOpen Spec Scheme Proj.mem_basicOpen Proj Proj.stalkIso' Proj.basicOpen Proj.basicOpen_mul Scheme.basicOpen_mul IsAffineOpen IsAffineHom Proj.awayToSection Scheme.basicOpen_le ProjectiveSpectrum.Proj.awayToSection_germ ProjSpace.X_mem_one Scheme.TwoAffineOpenCover Scheme.TwoAffineOpenCover.algebraOfHom ProjSpace.pullbackChart ProjSpace.twistObj ProjSpace.twistRes ProjSpace.twistGradedModule"
namespace ProjSpace
p2m_export "AlgebraicGeometry.ProjSpace" "π X_mem_one ratio map pullbackChart frameUnit restrictFun TwistCompatible restrictFun_restrictFun restrictFun_irrel restrictFun_refl restrictFun_algebraMap' twistObj twistObj.smul_val twistObj.algebraMap_smul twistRes twist pullbackOverlap pullbackOverlap_eq_inf frameUnit_cocycle frameUnit_self twistObj.add_val twistObj.zero_val twist_res_val twistFam twistGradedModule isAffineOpen_pullbackChart isAffineOpen_pullbackOverlap twistObj.ext"
namespace TwistGradedModuleSections
p2m_open "AlgebraicGeometry.ProjSpace AlgebraicGeometry"

attribute [local instance] MvPolynomial.gradedAlgebra

variable {A : Type u} [CommRing A] {N : ℕ} {X : Scheme.{u}}
  (φ : X ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) A)) (π : X ⟶ Spec (.of A)) (m : ℕ)

section Nat

variable {I J : Finset (Fin (N + 1))} {i₀ : Fin (N + 1)}

open FermatProofs.S_AlgebraicGeometry_ProjSpace_exists_isFG_hom_injective_saturated_twistGradedModule.AlgebraicGeometry.ProjSpace.TwistGradedModuleSections (Wop_le_chart invProd)
theorem invProd_eq_prod_dite {K : Finset (Fin (N + 1))} (hIK : I ⊆ K) (a : Fin (N + 1) → ℕ) (ha : ∀ j ∉ I, a j = 0) :
    invProd φ K i₀ a = ∏ j, (if hj : j ∈ I then restrictFun (Wop_le_chart φ (i₀ := i₀) (hIK hj)) (frameUnit φ j i₀) ^ a j else 1) := by
  classical
  unfold invProd

  have h1 : (∏ j ∈ K.attach, restrictFun (Wop_le_chart φ (i₀ := i₀) j.2) (frameUnit φ j i₀) ^ a j)
      = ∏ j ∈ K.attach, (fun j : Fin (N + 1) =>
          if hj : j ∈ K then restrictFun (Wop_le_chart φ (i₀ := i₀) hj) (frameUnit φ j i₀) ^ a j else 1) j := by
    refine Finset.prod_congr rfl fun j _ => ?_
    simp only [dite_eq_left j.2]
  rw [h1, Finset.prod_attach K (fun j : Fin (N + 1) =>
      if hj : j ∈ K then restrictFun (Wop_le_chart φ (i₀ := i₀) hj) (frameUnit φ j i₀) ^ a j else 1)]
  rw [Finset.prod_subset (Finset.subset_univ K)
    (f := fun j : Fin (N + 1) => if hj : j ∈ K then restrictFun (Wop_le_chart φ (i₀ := i₀) hj) (frameUnit φ j i₀) ^ a j else 1)
    (fun j _ hj => by simp only [dite_eq_right hj])]
  refine Finset.prod_congr rfl fun j _ => ?_
  by_cases hjI : j ∈ I
  · rw [dite_eq_left (hIK hjI), dite_eq_left hjI]
  · rw [dite_eq_right hjI]
    by_cases hjK : j ∈ K
    · rw [dite_eq_left hjK, ha j hjI, pow_zero]
    · rw [dite_eq_right hjK]

open FermatProofs.S_AlgebraicGeometry_ProjSpace_exists_isFG_hom_injective_saturated_twistGradedModule.AlgebraicGeometry.ProjSpace.TwistGradedModuleSections (Wop)
theorem restrictFun_invProd (hIJ : I ⊆ J) (a : Fin (N + 1) → ℕ) (ha : ∀ j ∉ I, a j = 0) :
    restrictFun (inf_le_inf_right (pullbackChart φ i₀) (interI_anti φ hIJ) : Wop φ J i₀ ≤ Wop φ I i₀) (invProd φ I i₀ a)
      = invProd φ J i₀ a := by
  classical
  rw [invProd_eq_prod_dite φ (subset_refl I) a ha, invProd_eq_prod_dite φ hIJ a ha, map_prod]
  refine Finset.prod_congr rfl fun j _ => ?_
  by_cases hjI : j ∈ I
  · rw [dite_eq_left hjI, dite_eq_left hjI, map_pow, restrictFun_restrictFun]
  · rw [dite_eq_right hjI, dite_eq_right hjI, map_one]

theorem secIncl_mk (hIJ : I ⊆ J) (x : ProjSpaceCech.GradedModule.Frac ((twistGradedModule φ π).shift (m : ℤ)) I) :
    ProjSpaceCech.GradedModule.secIncl ((twistGradedModule φ π).shift (m : ℤ)) hIJ (ProjSpaceCech.GradedModule.sec.mk _ I x)
      = ProjSpaceCech.GradedModule.sec.mk _ J ⟨x.denExp, fun j hj => x.hden j (fun h => hj (hIJ h)), x.num, x.hnum⟩ := rfl

open FermatProofs.S_AlgebraicGeometry_ProjSpace_exists_isFG_hom_injective_saturated_twistGradedModule.AlgebraicGeometry.ProjSpace.TwistGradedModuleSections (Psi Psi_mk_val_self interI_le twistObj_eq_of_val_eq)
theorem Psi_secIncl (hi₀ : i₀ ∈ I) (hIJ : I ⊆ J)
    (s : ProjSpaceCech.GradedModule.sec ((twistGradedModule φ π).shift (m : ℤ)) I) :
    Psi φ π m (hIJ hi₀) (ProjSpaceCech.GradedModule.secIncl _ hIJ s)
      = (twist π φ m).res (interI_anti φ hIJ) (Psi φ π m hi₀ s) := by
  induction s using Quotient.inductionOn with
  | h x =>
    apply twistObj_eq_of_val_eq φ π m (interI_le φ (hIJ hi₀))
    rw [show (⟦x⟧ : ProjSpaceCech.GradedModule.sec _ I) = ProjSpaceCech.GradedModule.sec.mk _ I x from rfl,
      secIncl_mk, Psi_mk_val_self, twist_res_val, Psi_mk_val_self]
    show restrictFun _ (x.num _ i₀) * invProd φ J i₀ x.denExp
      = restrictFun _ (restrictFun _ (x.num _ i₀) * invProd φ I i₀ x.denExp)
    rw [map_mul, restrictFun_restrictFun, restrictFun_invProd φ hIJ x.denExp x.hden]

end Nat

end AlgebraicGeometry.ProjSpace.TwistGradedModuleSections

namespace AlgebraicGeometry
p2m_export "AlgebraicGeometry" "Scheme.mem_basicOpen Scheme.basicOpen_res Surjective Scheme.preimage_basicOpen Spec Scheme Proj.mem_basicOpen Proj Proj.stalkIso' Proj.basicOpen Proj.basicOpen_mul Scheme.basicOpen_mul IsAffineOpen IsAffineHom Proj.awayToSection Scheme.basicOpen_le ProjectiveSpectrum.Proj.awayToSection_germ ProjSpace.X_mem_one Scheme.TwoAffineOpenCover Scheme.TwoAffineOpenCover.algebraOfHom ProjSpace.pullbackChart ProjSpace.twistObj ProjSpace.twistRes ProjSpace.twistGradedModule"
namespace ProjSpace
p2m_export "AlgebraicGeometry.ProjSpace" "π X_mem_one ratio map pullbackChart frameUnit restrictFun TwistCompatible restrictFun_restrictFun restrictFun_irrel restrictFun_refl restrictFun_algebraMap' twistObj twistObj.smul_val twistObj.algebraMap_smul twistRes twist pullbackOverlap pullbackOverlap_eq_inf frameUnit_cocycle frameUnit_self twistObj.add_val twistObj.zero_val twist_res_val twistFam twistGradedModule isAffineOpen_pullbackChart isAffineOpen_pullbackOverlap twistObj.ext"
namespace TwistGradedModuleSections
p2m_open "AlgebraicGeometry.ProjSpace AlgebraicGeometry"

attribute [local instance] MvPolynomial.gradedAlgebra

variable {A : Type u} [CommRing A] {N : ℕ} {X : Scheme.{u}}
  (φ : X ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) A)) (π : X ⟶ Spec (.of A)) (m : ℕ)

section Indep

variable {I : Finset (Fin (N + 1))} {i₀ i₁ : Fin (N + 1)} (hi₀ : i₀ ∈ I) (hi₁ : i₁ ∈ I)
include hi₀ hi₁

open FermatProofs.S_AlgebraicGeometry_ProjSpace_exists_isFG_hom_injective_saturated_twistGradedModule.AlgebraicGeometry.ProjSpace.TwistGradedModuleSections (Wop frameUnit_cocycle_of_le interI invProd)
theorem invProd_change (a : Fin (N + 1) → ℕ) (ha : ∀ j ∉ I, a j = 0) :
    restrictFun (inf_le_left : interI φ I ⊓ pullbackChart φ i₀ ⊓ pullbackChart φ i₁ ≤ Wop φ I i₀) (invProd φ I i₀ a)
      = restrictFun (le_inf (inf_le_left.trans inf_le_left) inf_le_right :
          interI φ I ⊓ pullbackChart φ i₀ ⊓ pullbackChart φ i₁ ≤ Wop φ I i₁) (invProd φ I i₁ a)
        * restrictFun (inf_le_right : interI φ I ⊓ pullbackChart φ i₀ ⊓ pullbackChart φ i₁ ≤ pullbackChart φ i₁)
            (frameUnit φ i₁ i₀) ^ (∑ j, a j) := by
  classical
  rw [invProd_eq_prod_dite φ (subset_refl I) a ha, invProd_eq_prod_dite φ (subset_refl I) a ha, map_prod, map_prod,
    ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j _ => ?_
  by_cases hj : j ∈ I
  · rw [dite_eq_left hj, dite_eq_left hj, map_pow, map_pow, restrictFun_restrictFun, restrictFun_restrictFun, ← mul_pow,
      frameUnit_cocycle_of_le φ j i₁ i₀]
  · rw [dite_eq_right hj, dite_eq_right hj, map_one, map_one, ha j hj, pow_zero, mul_one]

open FermatProofs.S_AlgebraicGeometry_ProjSpace_exists_isFG_hom_injective_saturated_twistGradedModule.AlgebraicGeometry.ProjSpace.TwistGradedModuleSections (Psi PsiNum Psi_mk_val_self frameUnit_mul_swap_of_le interI_le restrictFun_injective_of_eq twistObjOfFun twistObjOfFun_val twistObj_eq_of_val_eq)
theorem Psi_eq_of_mem : Psi φ π m hi₀ (I := I) = Psi φ π m hi₁ := by
  refine LinearMap.ext fun s => ?_
  induction s using Quotient.inductionOn with
  | h x =>

    apply twistObj_eq_of_val_eq φ π m (interI_le φ hi₀)
    rw [show (⟦x⟧ : ProjSpaceCech.GradedModule.sec _ I) = ProjSpaceCech.GradedModule.sec.mk _ I x from rfl, Psi_mk_val_self]

    rw [show Psi φ π m hi₁ (ProjSpaceCech.GradedModule.sec.mk _ I x) = twistObjOfFun φ π m (interI_le φ hi₁) (PsiNum φ π m x) from rfl,
      twistObjOfFun_val]

    have heq : interI φ I ⊓ pullbackChart φ i₀ ⊓ pullbackChart φ i₁ = Wop φ I i₀ :=
      inf_eq_left.mpr (inf_le_left.trans (interI_le φ hi₁))
    apply restrictFun_injective_of_eq heq
    obtain ⟨a, ha, f, hf⟩ := x
    have hcompat : TwistCompatible φ (((∑ j, (a j : ℤ)) + m).toNat) ⊤ (f ((∑ j, (a j : ℤ)) + m)) := hf.2.2 (by positivity)
    have hc := hcompat i₀ i₁

    simp only [PsiNum, map_mul, map_pow, restrictFun_restrictFun]
    rw [restrictFun_irrel (le_of_eq heq) inf_le_left]
    have hc' := congrArg (restrictFun (le_inf (le_inf (le_top) (inf_le_left.trans inf_le_right)) inf_le_right :
      interI φ I ⊓ pullbackChart φ i₀ ⊓ pullbackChart φ i₁ ≤ ((⊤ : X.Opens) ⊓ pullbackChart φ i₀) ⊓ pullbackChart φ i₁)) hc
    simp only [map_mul, map_pow, restrictFun_restrictFun] at hc'
    rw [hc', invProd_change φ hi₀ hi₁ a ha]

    have hto : (((∑ j, (a j : ℤ)) + m).toNat) = (∑ j, a j) + m := by
      have : ((∑ j, (a j : ℤ)) + m) = (((∑ j, a j) + m : ℕ) : ℤ) := by push_cast; rfl
      rw [this, Int.toNat_natCast]
    rw [hto, pow_add]

    have hsw := frameUnit_mul_swap_of_le φ i₀ i₁
      (inf_le_left.trans inf_le_right : interI φ I ⊓ pullbackChart φ i₀ ⊓ pullbackChart φ i₁ ≤ pullbackChart φ i₀)
      (inf_le_right : interI φ I ⊓ pullbackChart φ i₀ ⊓ pullbackChart φ i₁ ≤ pullbackChart φ i₁)

    calc _ = restrictFun (inf_le_left.trans inf_le_right : interI φ I ⊓ pullbackChart φ i₀ ⊓ pullbackChart φ i₁ ≤ pullbackChart φ i₀)
              (frameUnit φ i₀ i₁) ^ m
            * (restrictFun _ (f ((∑ j, (a j : ℤ)) + m) i₁) * restrictFun _ (invProd φ I i₁ a))
            * (restrictFun (inf_le_left.trans inf_le_right : interI φ I ⊓ pullbackChart φ i₀ ⊓ pullbackChart φ i₁ ≤ pullbackChart φ i₀)
                (frameUnit φ i₀ i₁)
              * restrictFun (inf_le_right : interI φ I ⊓ pullbackChart φ i₀ ⊓ pullbackChart φ i₁ ≤ pullbackChart φ i₁)
                (frameUnit φ i₁ i₀)) ^ (∑ j, a j) := by ring
      _ = _ := by rw [hsw, one_pow, mul_one]

end Indep

end AlgebraicGeometry.ProjSpace.TwistGradedModuleSections

end

namespace AlgebraicGeometry
p2m_export "AlgebraicGeometry" "Scheme.mem_basicOpen Scheme.basicOpen_res Surjective Scheme.preimage_basicOpen Spec Scheme Proj.mem_basicOpen Proj Proj.stalkIso' Proj.basicOpen Proj.basicOpen_mul Scheme.basicOpen_mul IsAffineOpen IsAffineHom Proj.awayToSection Scheme.basicOpen_le ProjectiveSpectrum.Proj.awayToSection_germ ProjSpace.X_mem_one Scheme.TwoAffineOpenCover Scheme.TwoAffineOpenCover.algebraOfHom ProjSpace.pullbackChart ProjSpace.twistObj ProjSpace.twistRes ProjSpace.twistGradedModule"
namespace ProjSpace
p2m_export "AlgebraicGeometry.ProjSpace" "π X_mem_one ratio map pullbackChart frameUnit restrictFun TwistCompatible restrictFun_restrictFun restrictFun_irrel restrictFun_refl restrictFun_algebraMap' twistObj twistObj.smul_val twistObj.algebraMap_smul twistRes twist pullbackOverlap pullbackOverlap_eq_inf frameUnit_cocycle frameUnit_self twistObj.add_val twistObj.zero_val twist_res_val twistFam twistGradedModule isAffineOpen_pullbackChart isAffineOpen_pullbackOverlap twistObj.ext"
p2m_open "AlgebraicGeometry.ProjSpace AlgebraicGeometry"

attribute [local instance] MvPolynomial.gradedAlgebra

open FermatProofs.S_AlgebraicGeometry_ProjSpace_exists_isFG_hom_injective_saturated_twistGradedModule.AlgebraicGeometry.ProjSpace (TwistGradedModuleSections.Psi)
theorem exists_sec_shift_twistGradedModule_equiv'
    {A : Type u} [CommRing A] {N : ℕ} {X : Scheme.{u}}
    (φ : X ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) A)) [IsAffineHom φ]
    (π : X ⟶ Spec (.of A)) (m : ℕ) :
    ∃ e : ∀ (I : Finset (Fin (N + 1))), I.Nonempty →
        (ProjSpaceCech.GradedModule.sec ((ProjSpace.twistGradedModule φ π).shift (m : ℤ)) I
          ≃ₗ[A] ProjSpace.twistObj π φ m (⨅ i ∈ I, ProjSpace.pullbackChart φ i)),
      ∀ (I J : Finset (Fin (N + 1))) (hI : I.Nonempty) (hIJ : I ⊆ J)
        (x : ProjSpaceCech.GradedModule.sec ((ProjSpace.twistGradedModule φ π).shift (m : ℤ)) I),
        e J (hI.mono hIJ) (ProjSpaceCech.GradedModule.secIncl _ hIJ x)
          = ProjSpace.twistRes π φ m
              (le_iInf fun i => le_iInf fun hi => (iInf_le _ i).trans (iInf_le _ (hIJ hi)) :
                (⨅ i ∈ J, ProjSpace.pullbackChart φ i) ≤ ⨅ i ∈ I, ProjSpace.pullbackChart φ i)
              (e I hI x) := by
  classical
  refine ⟨fun I hI => LinearEquiv.ofBijective (TwistGradedModuleSections.Psi φ π m hI.choose_spec) (TwistGradedModuleSections.Psi_bijective φ π m hI.choose_spec), ?_⟩
  intro I J hI hIJ x
  show TwistGradedModuleSections.Psi φ π m (hI.mono hIJ).choose_spec (ProjSpaceCech.GradedModule.secIncl _ hIJ x)
    = ProjSpace.twistRes π φ m _ (TwistGradedModuleSections.Psi φ π m hI.choose_spec x)
  rw [TwistGradedModuleSections.Psi_eq_of_mem φ π m (hI.mono hIJ).choose_spec (hIJ hI.choose_spec), TwistGradedModuleSections.Psi_secIncl]
  rfl

end AlgebraicGeometry.ProjSpace

theorem _root_.AlgebraicGeometry.ProjSpace.exists_sec_shift_twistGradedModule_equiv
    {A : Type u} [CommRing A] {N : ℕ} {X : Scheme.{u}}
    (φ : X ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) A)) [IsAffineHom φ]
    (π : X ⟶ Spec (.of A)) (m : ℕ) :
    ∃ e : ∀ (I : Finset (Fin (N + 1))), I.Nonempty →
        (ProjSpaceCech.GradedModule.sec ((ProjSpace.twistGradedModule φ π).shift (m : ℤ)) I
          ≃ₗ[A] ProjSpace.twistObj π φ m (⨅ i ∈ I, ProjSpace.pullbackChart φ i)),
      ∀ (I J : Finset (Fin (N + 1))) (hI : I.Nonempty) (hIJ : I ⊆ J)
        (x : ProjSpaceCech.GradedModule.sec ((ProjSpace.twistGradedModule φ π).shift (m : ℤ)) I),
        e J (hI.mono hIJ) (ProjSpaceCech.GradedModule.secIncl _ hIJ x)
          = ProjSpace.twistRes π φ m
              (le_iInf fun i => le_iInf fun hi => (iInf_le _ i).trans (iInf_le _ (hIJ hi)) :
                (⨅ i ∈ J, ProjSpace.pullbackChart φ i) ≤ ⨅ i ∈ I, ProjSpace.pullbackChart φ i)
              (e I hI x) :=
  AlgebraicGeometry.ProjSpace.exists_sec_shift_twistGradedModule_equiv' φ π m

end
end S_AlgebraicGeometry_ProjSpace_exists_sec_shift_twistGradedModule_equiv
end FermatProofs
end
section
namespace FermatProofs.S_AlgebraicGeometry_ProjSpace_exists_forall_subsingleton_HSucc_twist

set_option autoImplicit false
set_option maxHeartbeats 6400000
set_option linter.unusedSectionVars false

universe u

p2m_open "CategoryTheory AlgebraicGeometry FermatProofs.S_AlgebraicGeometry_ProjSpace_exists_forall_subsingleton_HSucc_twist.AlgebraicGeometry"

attribute [local instance] MvPolynomial.gradedAlgebra

noncomputable section

noncomputable section

open CategoryTheory Opposite MvPolynomial HomogeneousLocalization TopologicalSpace

namespace AlgebraicGeometry
p2m_export "AlgebraicGeometry" "IsFinite Spec Scheme Proj IsAffineHom ProjSpace.stdCoverPullback ProjSpace.π OModulePresheaf OModulePresheaf.d_apply ProjSpace.pullbackChart ProjSpace.restrictFun ProjSpace.restrictFun_restrictFun ProjSpace.restrictFun_refl ProjSpace.twistObj ProjSpace.twistRes ProjSpace.twist ProjSpace.twistGradedModule ProjSpace.twistObj.ext ProjSpace.exists_sec_shift_twistGradedModule_equiv ProjSpace.exists_isFG_hom_injective_saturated_twistGradedModule"
namespace ProjSpace
p2m_export "AlgebraicGeometry.ProjSpace" "stdCoverPullback π map pullbackChart restrictFun restrictFun_restrictFun restrictFun_refl twistObj twistRes twistRes_val twist twistGradedModule twistObj.ext exists_sec_shift_twistGradedModule_equiv exists_isFG_hom_injective_saturated_twistGradedModule"
namespace Pack
p2m_open "AlgebraicGeometry.ProjSpace AlgebraicGeometry"

attribute [local instance] MvPolynomial.gradedAlgebra

variable {A : Type u} [CommRing A] {N : ℕ} {X : Scheme.{u}}
  (φ : X ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) A)) [IsAffineHom φ] (π : X ⟶ Spec (.of A)) (m : ℕ)

def idxEquiv (i : ℕ) : (ProjSpace.stdCoverPullback φ).Idx i ≃ ProjSpaceCech.Idx N i where
  toFun s := ⟨fun k => (s.1 k).down, fun _ _ h => (s.2 h : _)⟩
  invFun s := ⟨fun k => ULift.up (s.1 k), fun _ _ h => (s.2 h : _)⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := Subtype.ext rfl

theorem inter_eq (i : ℕ) (s : (ProjSpace.stdCoverPullback φ).Idx i) :
    (ProjSpace.stdCoverPullback φ).inter s = ⨅ j ∈ ProjSpaceCech.Idx.img N (idxEquiv φ i s), ProjSpace.pullbackChart φ j := by
  refine le_antisymm (le_iInf fun j => le_iInf fun hj => ?_) (le_iInf fun k => ?_)
  · obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hj
    exact iInf_le (fun k => (ProjSpace.stdCoverPullback φ).U (s.1 k)) k
  · exact iInf_le_of_le ((idxEquiv φ i s).1 k) (iInf_le _ (Finset.mem_image_of_mem _ (Finset.mem_univ k)))

omit [IsAffineHom φ] in
theorem twistRes_val {U V : X.Opens} (h : U ≤ V) (g : ProjSpace.twistObj π φ m V) (i : Fin (N + 1)) :
    (ProjSpace.twistRes π φ m h g).val i = ProjSpace.restrictFun (inf_le_inf_right _ h) (g.val i) := rfl

omit [IsAffineHom φ] in
theorem twistRes_twistRes {U V W : X.Opens} (h : U ≤ V) (h' : V ≤ W) (g : ProjSpace.twistObj π φ m W) :
    ProjSpace.twistRes π φ m h (ProjSpace.twistRes π φ m h' g) = ProjSpace.twistRes π φ m (h.trans h') g := by
  refine ProjSpace.twistObj.ext (funext fun i => ?_)
  simp only [twistRes_val, ProjSpace.restrictFun_restrictFun]

omit [IsAffineHom φ] in
theorem twistRes_self {U : X.Opens} (h : U ≤ U) (g : ProjSpace.twistObj π φ m U) : ProjSpace.twistRes π φ m h g = g := by
  refine ProjSpace.twistObj.ext (funext fun i => ?_)
  rw [twistRes_val]
  exact ProjSpace.restrictFun_refl _

open FermatProofs.S_AlgebraicGeometry_OModulePresheaf_cechFinite_unit_of_isClosedImmersion_proj.AlgebraicGeometry.ProjSpace.ClosedImmersionCech (altImg_nonempty)
def chainFwd (i : ℕ) :
    ProjSpaceCech.GradedModule.cochain ((ProjSpace.twistGradedModule φ π).shift (m : ℤ)) i
      →ₗ[A] (ProjSpace.twist π φ m).cochain (ProjSpace.stdCoverPullback φ) i :=
  LinearMap.pi fun s => (ProjSpace.twistRes π φ m (inter_eq φ i s).le)
    ∘ₗ ((AlgebraicGeometry.ProjSpace.exists_sec_shift_twistGradedModule_equiv φ π m).choose (ProjSpaceCech.Idx.img N (idxEquiv φ i s)) (altImg_nonempty _)).toLinearMap
    ∘ₗ LinearMap.proj (idxEquiv φ i s)

def chainMapBackward (i : ℕ) :
    (ProjSpace.twist π φ m).cochain (ProjSpace.stdCoverPullback φ) i
      →ₗ[A] ProjSpaceCech.GradedModule.cochain ((ProjSpace.twistGradedModule φ π).shift (m : ℤ)) i :=
  LinearMap.pi fun s => ((AlgebraicGeometry.ProjSpace.exists_sec_shift_twistGradedModule_equiv φ π m).choose (ProjSpaceCech.Idx.img N s) (altImg_nonempty s)).symm.toLinearMap
    ∘ₗ (ProjSpace.twistRes π φ m (inter_eq φ i ((idxEquiv φ i).symm s)).ge)
    ∘ₗ LinearMap.proj ((idxEquiv φ i).symm s)

theorem chainFwd_apply (i : ℕ) (f : ProjSpaceCech.GradedModule.cochain ((ProjSpace.twistGradedModule φ π).shift (m : ℤ)) i)
    (s : (ProjSpace.stdCoverPullback φ).Idx i) :
    chainFwd φ π m i f s = ProjSpace.twistRes π φ m (inter_eq φ i s).le
      ((AlgebraicGeometry.ProjSpace.exists_sec_shift_twistGradedModule_equiv φ π m).choose (ProjSpaceCech.Idx.img N (idxEquiv φ i s)) (altImg_nonempty _) (f (idxEquiv φ i s))) := rfl

theorem chainMapBackward_apply (i : ℕ) (g : (ProjSpace.twist π φ m).cochain (ProjSpace.stdCoverPullback φ) i) (s : ProjSpaceCech.Idx N i) :
    chainMapBackward φ π m i g s = ((AlgebraicGeometry.ProjSpace.exists_sec_shift_twistGradedModule_equiv φ π m).choose (ProjSpaceCech.Idx.img N s) (altImg_nonempty s)).symm
      (ProjSpace.twistRes π φ m (inter_eq φ i ((idxEquiv φ i).symm s)).ge (g ((idxEquiv φ i).symm s))) := rfl

def chainEquiv (i : ℕ) :
    ProjSpaceCech.GradedModule.cochain ((ProjSpace.twistGradedModule φ π).shift (m : ℤ)) i
      ≃ₗ[A] (ProjSpace.twist π φ m).cochain (ProjSpace.stdCoverPullback φ) i := by
  refine LinearEquiv.ofLinearMap (chainFwd φ π m i) (chainMapBackward φ π m i) ?_ ?_
  · refine LinearMap.ext fun g => funext fun s => ?_
    rw [LinearMap.comp_apply, chainFwd_apply, chainMapBackward_apply, LinearEquiv.apply_symm_apply, LinearMap.id_apply]
    show ProjSpace.twistRes π φ m (inter_eq φ i s).le (ProjSpace.twistRes π φ m (inter_eq φ i s).ge (g s)) = g s
    rw [twistRes_twistRes, twistRes_self]
  · refine LinearMap.ext fun f => funext fun s => ?_
    rw [LinearMap.comp_apply, chainMapBackward_apply, chainFwd_apply, LinearMap.id_apply]
    have hid : ∀ y : ProjSpace.twistObj π φ m (⨅ j ∈ ProjSpaceCech.Idx.img N s, ProjSpace.pullbackChart φ j),
        ProjSpace.twistRes π φ m (inter_eq φ i ((idxEquiv φ i).symm s)).ge
          (ProjSpace.twistRes π φ m (inter_eq φ i ((idxEquiv φ i).symm s)).le y) = y := fun y => by
      refine ProjSpace.twistObj.ext (funext fun k => ?_)
      simp only [twistRes_val, ProjSpace.restrictFun_restrictFun]
      exact ProjSpace.restrictFun_refl _
    exact (congrArg ((AlgebraicGeometry.ProjSpace.exists_sec_shift_twistGradedModule_equiv φ π m).choose (ProjSpaceCech.Idx.img N s) (altImg_nonempty s)).symm (hid _)).trans
      (((AlgebraicGeometry.ProjSpace.exists_sec_shift_twistGradedModule_equiv φ π m).choose (ProjSpaceCech.Idx.img N s) (altImg_nonempty s)).symm_apply_apply (f s))

theorem chainEquiv_apply (i : ℕ) (f : ProjSpaceCech.GradedModule.cochain ((ProjSpace.twistGradedModule φ π).shift (m : ℤ)) i)
    (s : (ProjSpace.stdCoverPullback φ).Idx i) :
    chainEquiv φ π m i f s = ProjSpace.twistRes π φ m (inter_eq φ i s).le
      ((AlgebraicGeometry.ProjSpace.exists_sec_shift_twistGradedModule_equiv φ π m).choose (ProjSpaceCech.Idx.img N (idxEquiv φ i s)) (altImg_nonempty _) (f (idxEquiv φ i s))) := rfl

theorem idxEquiv_face (i : ℕ) (s : (ProjSpace.stdCoverPullback φ).Idx (i + 1)) (j : Fin (i + 2)) :
    idxEquiv φ i ((ProjSpace.stdCoverPullback φ).face s j) = ProjSpaceCech.Idx.face N (idxEquiv φ (i + 1) s) j := rfl

theorem chainEquiv_comm (i : ℕ) (f : ProjSpaceCech.GradedModule.cochain ((ProjSpace.twistGradedModule φ π).shift (m : ℤ)) i) :
    chainEquiv φ π m (i + 1) (ProjSpaceCech.GradedModule.d _ i f)
      = (ProjSpace.twist π φ m).d (ProjSpace.stdCoverPullback φ) i (chainEquiv φ π m i f) := by
  funext s
  rw [chainEquiv_apply, ProjSpaceCech.GradedModule.d_apply, OModulePresheaf.d_apply, map_sum, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_smul, map_smul, ProjSpaceCech.GradedModule.faceRes,
    show ((-1 : A) ^ (j : ℕ)) = (((-1 : ℤ) ^ (j : ℕ) : ℤ) : A) from by push_cast; ring, Int.cast_smul_eq_zsmul]
  refine congrArg (((-1 : ℤ) ^ (j : ℕ)) • ·) ?_
  rw [(AlgebraicGeometry.ProjSpace.exists_sec_shift_twistGradedModule_equiv φ π m).choose_spec _ _ (altImg_nonempty _)
    (ProjSpaceCech.Idx.img_face_subset N (idxEquiv φ (i + 1) s) j)]
  show ProjSpace.twistRes π φ m _ (ProjSpace.twistRes π φ m _ _)
    = ProjSpace.twistRes π φ m ((ProjSpace.stdCoverPullback φ).inter_le_inter_face s j) (chainEquiv φ π m i f _)
  rw [chainEquiv_apply]
  refine ProjSpace.twistObj.ext (funext fun k => ?_)
  simp only [twistRes_val, ProjSpace.restrictFun_restrictFun]
  rfl

theorem nonempty_H_equiv_HSucc (i : ℕ) :
    Nonempty (ProjSpaceCech.GradedModule.H ((ProjSpace.twistGradedModule φ π).shift (m : ℤ)) (i + 1)
      ≃ₗ[A] (ProjSpace.twist π φ m).HSucc (ProjSpace.stdCoverPullback φ) i) :=
  (LinearMap.nonempty_kerModRange_equiv_of_equiv_comm
    (C := fun i => ProjSpaceCech.GradedModule.cochain ((ProjSpace.twistGradedModule φ π).shift (m : ℤ)) i)
    (C' := fun i => (ProjSpace.twist π φ m).cochain (ProjSpace.stdCoverPullback φ) i)
    (fun i => ProjSpaceCech.GradedModule.d _ i) (fun i => (ProjSpace.twist π φ m).d (ProjSpace.stdCoverPullback φ) i)
    (chainEquiv φ π m) (fun i x => chainEquiv_comm φ π m i x)).2 i

end AlgebraicGeometry.ProjSpace.Pack

end

noncomputable section

open CategoryTheory Opposite MvPolynomial HomogeneousLocalization TopologicalSpace

namespace AlgebraicGeometry
p2m_export "AlgebraicGeometry" "IsFinite Spec Scheme Proj IsAffineHom ProjSpace.stdCoverPullback ProjSpace.π OModulePresheaf OModulePresheaf.d_apply ProjSpace.pullbackChart ProjSpace.restrictFun ProjSpace.restrictFun_restrictFun ProjSpace.restrictFun_refl ProjSpace.twistObj ProjSpace.twistRes ProjSpace.twist ProjSpace.twistGradedModule ProjSpace.twistObj.ext ProjSpace.exists_sec_shift_twistGradedModule_equiv ProjSpace.exists_isFG_hom_injective_saturated_twistGradedModule"
namespace ProjSpace
p2m_export "AlgebraicGeometry.ProjSpace" "stdCoverPullback π map pullbackChart restrictFun restrictFun_restrictFun restrictFun_refl twistObj twistRes twistRes_val twist twistGradedModule twistObj.ext exists_sec_shift_twistGradedModule_equiv exists_isFG_hom_injective_saturated_twistGradedModule"
namespace TV
p2m_open "AlgebraicGeometry.ProjSpace AlgebraicGeometry"

attribute [local instance] MvPolynomial.gradedAlgebra

variable {A : Type u} [CommRing A] [IsNoetherianRing A] {N : ℕ} {X : Scheme.{u}}
  (φ : X ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) A)) [IsFinite φ] (π : X ⟶ Spec (.of A))

theorem sat_shift {M' : ProjSpaceCech.GradedModule A N} (ψ : ProjSpaceCech.GradedModule.Hom M' (ProjSpace.twistGradedModule φ π))
    (hsat : ∀ (j : Fin (N + 1)) (e : ℤ), ∀ x ∈ (ProjSpace.twistGradedModule φ π).grade e,
      ∃ k : ℕ, ∃ x' ∈ M'.grade (e + k), ψ.toLinearMap x' = ((ProjSpace.twistGradedModule φ π).xMul j ^ k) x) (m : ℕ) :
    ∀ (j : Fin (N + 1)) (e : ℤ), ∀ x ∈ ((ProjSpace.twistGradedModule φ π).shift (m : ℤ)).grade e,
      ∃ k : ℕ, ∃ x' ∈ (M'.shift (m : ℤ)).grade (e + k),
        (ψ.shift (m : ℤ)).toLinearMap x' = (((ProjSpace.twistGradedModule φ π).shift (m : ℤ)).xMul j ^ k) x := by
  intro j e x hx
  obtain ⟨k, x', hx', heq⟩ := hsat j (e + m) x hx
  refine ⟨k, x', ?_, heq⟩
  show x' ∈ M'.grade (e + k + m)
  rw [add_right_comm]; exact hx'

theorem exists_forall_subsingleton_HSucc_twist (hπ : φ ≫ ProjSpace.π A N = π) :
    ∃ m₀ : ℕ, ∀ m : ℕ, m₀ ≤ m → ∀ i : ℕ,
      Subsingleton ((ProjSpace.twist π φ m).HSucc (ProjSpace.stdCoverPullback φ) i) := by
  obtain ⟨M', ψ, hFG, hinj, hsat⟩ := AlgebraicGeometry.ProjSpace.exists_isFG_hom_injective_saturated_twistGradedModule φ π hπ
  obtain ⟨d₀, hd₀⟩ := ProjSpaceCech.GradedModule.subsingleton_cohomology_shift_of_isFG M' hFG
  refine ⟨d₀.toNat, fun m hm i => ?_⟩
  have h1 : Subsingleton (ProjSpaceCech.GradedModule.H (M'.shift (m : ℤ)) (i + 1)) :=
    hd₀ (m : ℤ) (by omega) (i + 1) (by omega)
  have hbij := ProjSpaceCech.GradedModule.Hom.cohomologyMap_bijective_of_saturated (ψ.shift (m : ℤ)) hinj (sat_shift φ π ψ hsat m) (i + 1)
  have h2 : Subsingleton (ProjSpaceCech.GradedModule.H ((ProjSpace.twistGradedModule φ π).shift (m : ℤ)) (i + 1)) :=
    hbij.2.subsingleton
  obtain ⟨e⟩ := AlgebraicGeometry.ProjSpace.Pack.nonempty_H_equiv_HSucc φ π m i
  exact e.symm.toEquiv.subsingleton

end AlgebraicGeometry.ProjSpace.TV

end

theorem _root_.AlgebraicGeometry.ProjSpace.exists_forall_subsingleton_HSucc_twist
    {A : Type u} [CommRing A] [IsNoetherianRing A] {N : ℕ} {X : Scheme.{u}}
    (φ : X ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) A)) [IsFinite φ]
    (π : X ⟶ Spec (.of A)) (hπ : φ ≫ ProjSpace.π A N = π) :
    ∃ m₀ : ℕ, ∀ m : ℕ, m₀ ≤ m → ∀ i : ℕ,
      Subsingleton ((ProjSpace.twist π φ m).HSucc (ProjSpace.stdCoverPullback φ) i) :=
  AlgebraicGeometry.ProjSpace.TV.exists_forall_subsingleton_HSucc_twist φ π hπ

end
end S_AlgebraicGeometry_ProjSpace_exists_forall_subsingleton_HSucc_twist
end FermatProofs
end
