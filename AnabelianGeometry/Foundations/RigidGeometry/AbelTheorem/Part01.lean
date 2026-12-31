import Mathlib
import AnabelianGeometry.Foundations.RigidGeometry.AbelTheorem.PointDivisorSums
import AnabelianGeometry.Foundations.RigidGeometry.AbelTheorem.TrivialClasses
noncomputable section
open Classical Filter
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
open ArtinSchreierPicard (Val IsPrincipalDivisorOf Ac OnK PicardTorsionBasis)

theorem mul_add_mul_toNat_neg (z : ℤ) (n : ℕ) : (n : ℤ) * z + (n : ℤ) * ((-z).toNat : ℤ) = ((n * z.toNat : ℕ) : ℤ) := by
  have h1 := Int.toNat_sub_toNat_neg z
  push_cast
  linear_combination (-(n : ℤ)) * h1

theorem norm_constant_eq {r : ℕ} {O S K : Type} [NormedCommRing O] [NormedCommRing S] [NormedCommRing K] {D : PolarGapData r O}
    (C : PolarGapLaurentChart D S K) (t : S) : ‖C.c t‖ = ‖t‖ := by
  refine le_antisymm ((C.nr _ ‖t‖ (norm_nonneg _)).2 fun j i => ?_) ?_
  · rw [C.cs]; split_ifs
    · exact le_rfl
    · rw [norm_zero]; exact norm_nonneg _
  · have h := (C.nr (C.c t) ‖C.c t‖ (norm_nonneg _)).1 le_rfl 0 0
    rwa [C.cs, if_pos rfl] at h

theorem prod_pow_mul_eq_prod_pow_pow {K ι : Type} [CommMonoid K] [Fintype ι] (p : ι → K) (e : ι → ℕ) (n : ℕ) :
    ∏ s, p s ^ (n * e s) = (∏ s, p s ^ e s) ^ n := by
  rw [← Finset.prod_pow]
  exact Finset.prod_congr rfl fun s _ => by rw [mul_comm, pow_mul]

end PadicSections.G.LocalCurveModels
