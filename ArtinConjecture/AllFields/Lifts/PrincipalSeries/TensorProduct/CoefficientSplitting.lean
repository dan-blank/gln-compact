import ArtinConjecture.AllFields.Lifts.PrincipalSeries.TensorProduct.CompactInduction
noncomputable section
namespace ArtinAllFields.GaloisLifts.Fn.TensorCompactInduction
open ArtinAllFields.Cx Ch Topology
open scoped Pointwise
open ArithmeticGroupCohomology (localToAdelicGL localComponentGL)
open AdelicSymplecticBasics (Fv)
open Top.PrincipalSeries₂ (cmp_ext cmp_part cmp_loc_self cmp_loc_ne)
variable {p N : ℕ} [Fact p.Prime] {K Λ W : Type} [Field K] [NumberField K] [CommRing Λ] [AddCommGroup W] [Module Λ W] (X : Side p K)
  {S S' : Set (Pl K)} {w : Pl K} {U : Subgroup (GA K N)} {π π' : Submodule Λ (GA K N → W)} {f : GA K N → W}

local macro "places " w:term:max S:term:max h:term:max : tactic => `(tactic| (
  refine cmp_ext fun v => ?_
  by_cases e : v = $w
  · rw [e]; simp [cmp_part, cmp_loc_self, mul_assoc, $h:term]
  · by_cases m : v ∈ $S <;> simp [cmp_part, cmp_loc_ne e, e, m, mul_assoc]))

theorem cont_loc (v : Pl K) : Continuous (localToAdelicGL (ι := Fin N) v) := Continuous.units_map _ (continuous_matrix fun i j =>
  (AutomorphicRepresentationsGL.continuous_update_finiteAdele v (a := (1 : Matrix (Fin N) (Fin N) (AutomorphicRepresentationsGL.FiniteAdeles₄ K)) i j) fun u => by rw [Matrix.one_apply]; split_ifs <;> simp).comp
    (continuous_id.matrix_elem i j))

variable {H : Subgroup (GL (Fin N) (Fv K w))} {χ : H →* Λˣ}

end ArtinAllFields.GaloisLifts.Fn.TensorCompactInduction
