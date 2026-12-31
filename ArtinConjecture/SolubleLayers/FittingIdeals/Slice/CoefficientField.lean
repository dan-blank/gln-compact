import ArtinConjecture.SolubleLayers.Algebra.IwasawaAlgebra.Main
import ArtinConjecture.SolubleLayers.Algebra.CompleteLocalRings.Completeness
namespace ArtinSoluble.R.Nine
open Polynomial IsLocalRing Iwasawa

variable (p : ℕ) [Fact p.Prime] (Λ : Type) [CommRing Λ]

variable {Λ} [IsDomain Λ]

theorem exists_splits {P : Λ[X]} (hP : P.Monic) : ∃ (B : Type) (_ : CommRing B) (_ : IsDomain B) (_ : Algebra Λ B),
    Module.Finite Λ B ∧ FaithfulSMul Λ B ∧ (P.map (algebraMap Λ B)).Splits := by
  let L := AlgebraicClosure (FractionRing Λ)
  have hinj : Function.Injective (algebraMap Λ L) := by
    rw [IsScalarTower.algebraMap_eq Λ (FractionRing Λ) L]
    exact (algebraMap (FractionRing Λ) L).injective.comp (IsFractionRing.injective Λ _)
  refine ⟨Algebra.adjoin Λ (P.rootSet L), inferInstance, inferInstance, inferInstance,
    Algebra.finite_adjoin_of_finite_of_isIntegral (P.rootSet_finite L) fun x hx => ⟨P, hP, (mem_rootSet'.mp hx).2⟩,
    (faithfulSMul_iff_algebraMap_injective _ _).mpr fun a b h => hinj (congrArg Subtype.val h), ?_⟩
  refine Splits.of_splits_map_of_injective (i := algebraMap _ L) Subtype.val_injective (IsAlgClosed.splits _) fun a ha => ?_
  rw [map_map, ← IsScalarTower.algebraMap_eq] at ha
  classical
  exact ⟨⟨a, Algebra.subset_adjoin (by simpa only [rootSet_def, Finset.mem_coe, Multiset.mem_toFinset] using ha)⟩, rfl⟩

variable [IsLocalRing Λ] [IsNoetherianRing Λ] [IsAdicComplete (maximalIdeal Λ) Λ]

end ArtinSoluble.R.Nine
