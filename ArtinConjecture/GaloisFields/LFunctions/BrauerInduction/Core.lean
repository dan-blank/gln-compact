import ArtinConjecture.GaloisFields.LFunctions.BrauerInduction.InducedFamilies
import ArtinConjecture.GaloisFields.GaloisRepresentations.DeformationData.CyclotomicFixed
set_option autoImplicit false
set_option maxHeartbeats 800000
open NumberField Filter
noncomputable section
namespace ArtinGaloisProofs.brauerCore
open LocalCorrespondence (lf WD)
open ArtinGalois.Par ArtinGalois.Pair ArtinGalois.E ArtinGaloisProofs.FunctionalFamilySums

theorem stable_of_galois {F L : DworkFamily.St.Fld} (h : F ≤ L) (hg : letI := ArtinGalois.alg h; IsGalois F L) :
    ArtinGaloisProofs.B3setup.Stable (DworkFamily.St.Gal F) L := by
  letI := ArtinGalois.alg h
  intro g hgF x hx
  have hn : Normal F L := hg.to_normal
  let y : L := ⟨x, hx⟩
  have hint : IsIntegral F y := hn.isIntegral y
  have hfix : ∀ c : F, g (c : DworkFamily.St.Qb) = c := fun c =>
    (IntermediateField.mem_fixingSubgroup_iff _ _).1 hgF c c.2
  have hcomp : (g : DworkFamily.St.Qb →+* DworkFamily.St.Qb).comp (algebraMap F DworkFamily.St.Qb) = algebraMap F DworkFamily.St.Qb := by
    ext c; exact hfix c
  have h0 : Polynomial.eval₂ (algebraMap F DworkFamily.St.Qb) x (minpoly F y) = 0 := by
    have := congrArg (algebraMap L DworkFamily.St.Qb) (minpoly.aeval F y)
    rw [map_zero, Polynomial.aeval_def, Polynomial.hom_eval₂] at this
    exact this
  have hroot : (((minpoly F y).map (algebraMap F L)).map (algebraMap L DworkFamily.St.Qb)).IsRoot (g x) := by
    rw [Polynomial.map_map, Polynomial.IsRoot, Polynomial.eval_map]
    have := congrArg (g : DworkFamily.St.Qb →+* DworkFamily.St.Qb) h0
    rw [map_zero, Polynomial.hom_eval₂, hcomp] at this
    exact this
  obtain ⟨z, hz⟩ := (hn.splits y).mem_range_of_isRoot (Polynomial.map_ne_zero (minpoly.ne_zero hint)) hroot
  rw [← hz]; exact z.2

theorem galOver_of_galois {F L : DworkFamily.St.Fld} (h : F ≤ L) (hg : letI := ArtinGalois.alg h; IsGalois F L) :
    CharactersWithLocalConditions.GalOver F L :=
  ArtinGaloisProofs.B3setup.galOver_of h (stable_of_galois h hg)

theorem split_sum {k : ℕ} (n : Fin k → ℤ) (t : Fin k → ℂ) :
    ∑ i, (((n i).toNat : ℕ) : ℂ) * t i = ∑ i, (n i : ℂ) * t i + ∑ i, (((-n i).toNat : ℕ) : ℂ) * t i := by
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have := Int.toNat_sub_toNat_neg (n i)
  have h2 : ((((n i).toNat : ℤ) - ((-n i).toNat : ℤ) : ℤ) : ℂ) = (n i : ℂ) := by rw [this]
  push_cast at h2
  linear_combination (t i) * h2

end ArtinGaloisProofs.brauerCore
