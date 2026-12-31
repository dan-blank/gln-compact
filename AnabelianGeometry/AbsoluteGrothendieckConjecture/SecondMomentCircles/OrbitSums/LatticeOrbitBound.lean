import AnabelianGeometry.AbsoluteGrothendieckConjecture.SecondMomentCircles.OrbitSums.LatticeLinearMaps
import AnabelianGeometry.AbsoluteGrothendieckConjecture.SecondMomentCircles.Statements.LatticeDistributions
import AnabelianGeometry.AbsoluteGrothendieckConjecture.SecondMomentCircles.Statements.PrincipalUnits

namespace AbsoluteGrothendieck.SecondMomentDistributions.LatticeOrbitSums
open AbsoluteGrothendieck.SecondMomentDistributions
noncomputable section
variable (p : ℕ) [hp : Fact p.Prime]

theorem orb_cell_clopen {ι : Type} [Finite ι] (n : ℕ) (a : Lat p ι) : IsClopen (cell p n a) := by
  have h : cell p n a = ⋂ i, (fun x : Lat p ι => x i) ⁻¹' Metric.closedBall (a i) (InvPrimePow₂ p n) := by
    ext x
    simp [cell, Set.mem_iInter, dist_eq_norm]
  rw [h]
  exact isClopen_iInter_of_finite fun i =>
    (IsUltrametricDist.isClopen_closedBall (a i)
      (zpow_pos (by exact_mod_cast hp.out.pos) _).ne').preimage (continuous_apply i)

open Classical in
theorem orb_ind_val {ι : Type} (n : ℕ) (g : LocallyConstant (Lat p ι) ℂ_[p])
    (a : ι → ZMod (p ^ n)) (hg : IsInd p g (cell p n (orb_lift p n a))) (x : Lat p ι) :
    g x = if orb_red p n x = a then 1 else 0 := by
  by_cases h : orb_red p n x = a
  · rw [if_pos h]; exact (hg x).1 ((orb_mem_cell_iff p n a x).2 h)
  · rw [if_neg h]; exact (hg x).2 (fun hx => h ((orb_mem_cell_iff p n a x).1 hx))

end
end AbsoluteGrothendieck.SecondMomentDistributions.LatticeOrbitSums
