import Mathlib
import AnabelianGeometry.Foundations.FundamentalGroups.CuspidalInertia.FrobeniusPower
import AnabelianGeometry.Foundations.FundamentalGroups.GenericTower.OneSidedCuspStatements
import AnabelianGeometry.Foundations.FundamentalGroups.BackAndForth.OpenSubgroups
import AnabelianGeometry.Foundations.FundamentalGroups.BackAndForth.GenusTorsionTransport
import AnabelianGeometry.Foundations.FundamentalGroups.TowerGaloisGroup.Monotone
import AnabelianGeometry.Foundations.Curves.MovingPoints.PlacesBelow
import AnabelianGeometry.Foundations.Curves.ReductionLifting.PlaceBelow
import AnabelianGeometry.Foundations.FundamentalGroups.TowerGaloisGroup.Main

noncomputable section

namespace PadicSections
namespace G

open B

variable {k L A : Type} [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A] {l : ℕ}
  {S : Set (HPlace k L)}

theorem finite_orbit_of_finite_orbit_algebraMap (hAlg : Algebra.IsAlgebraic L A) (ph : twT k L A l S ≃+* twT k L A l S)
    (h5 : ∀ x : L, {y | ∃ m : ℕ, (⇑ph)^[m] (algebraMap L _ x) = y}.Finite)
    (y : twT k L A l S) : {z | ∃ m : ℕ, (⇑ph)^[m] y = z}.Finite := by
  classical
  haveI : Algebra.IsIntegral L (twT k L A l S) := inferInstance
  have hint : IsIntegral L y := Algebra.IsIntegral.isIntegral y
  set p := minpoly L y with hp
  set d := p.natDegree
  let C : Fin (d + 1) → Set (twT k L A l S) :=
    fun i => {z | ∃ m : ℕ, (⇑ph)^[m] (algebraMap L _ (p.coeff i)) = z}
  have hC : ∀ i, (C i).Finite := fun i => h5 _
  let Φ : (Fin (d + 1) → twT k L A l S) → Polynomial (twT k L A l S) :=
    fun v => ∑ i : Fin (d + 1), Polynomial.monomial (i : ℕ) (v i)
  have hfin : (⋃ v ∈ Set.univ.pi C, ((Φ v).roots.toFinset : Set (twT k L A l S))).Finite :=
    (Set.Finite.pi hC).biUnion fun v _ => Finset.finite_toSet _
  apply hfin.subset
  rintro _ ⟨m, rfl⟩
  let q := p.map (((ph ^ m).toRingHom).comp (algebraMap L (twT k L A l S)))
  have hq0 : q ≠ 0 := ((minpoly.monic hint).map _).ne_zero
  have hroot : q.eval ((ph ^ m) y) = 0 := by
    rw [Polynomial.eval_map]
    have e : (ph ^ m) y = ((ph ^ m).toRingHom) y := rfl
    rw [e, ← Polynomial.hom_eval₂, ← Polynomial.aeval_def, minpoly.aeval, map_zero]
  have hqΦ : q = Φ (fun i => (⇑ph)^[m] (algebraMap L _ (p.coeff i))) := by
    have hdeg : q.natDegree < d + 1 := Nat.lt_succ_of_le (Polynomial.natDegree_map_le)
    rw [Polynomial.as_sum_range' q (d + 1) hdeg]
    simp only [Φ]
    rw [← Fin.sum_univ_eq_sum_range (fun i => Polynomial.monomial i (q.coeff i))]
    congr 1
    ext1 i
    congr 1
    rw [Polynomial.coeff_map, ← ringEquiv_pow_apply_eq_iterate₄]
    rfl
  refine Set.mem_biUnion (x := fun i : Fin (d + 1) => (⇑ph)^[m] (algebraMap L _ (p.coeff i))) ?_ ?_
  · intro i _
    exact ⟨m, rfl⟩
  · rw [← hqΦ, Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hq0,
      Polynomial.IsRoot, ← ringEquiv_pow_apply_eq_iterate₄]
    exact hroot

end G
end PadicSections

end
