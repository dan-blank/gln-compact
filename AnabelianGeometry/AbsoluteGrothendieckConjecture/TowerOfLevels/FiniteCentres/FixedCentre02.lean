import AnabelianGeometry.AbsoluteGrothendieckConjecture.TowerOfLevels.Ramification.CentreExistence02
import AnabelianGeometry.AbsoluteGrothendieckConjecture.TowerOfLevels.TowerPoints.Specialisations
import AnabelianGeometry.AbsoluteGrothendieckConjecture.TowerOfLevels.LevelMatrices.BlockCompatibility

namespace AbsoluteGrothendieck.LevelTower.Fi
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.L0
  AbsoluteGrothendieck.CrossedProductTowers Filter Topology Matrix
noncomputable section
variable {p : ℕ} [Fact p.Prime]

open AbsoluteGrothendieck.LevelTower.Rm AbsoluteGrothendieck.LevelTower.Tw AbsoluteGrothendieck.LevelTower.Nl

section Res
variable {K : Type} [Field K] [Algebra (Qb p) K] {O : Place (Qb p) K}

def isResidueAtPlace (O : Place (Qb p) K) (u : K) (c : Qb p) : Prop := O.1.valuation (u - algebraMap (Qb p) K c) < 1

theorem finiteCentre_res_le {u : K} {c : Qb p} (h : isResidueAtPlace O u c) : O.1.valuation u ≤ 1 := by
  have := O.1.valuation.map_add_le h.le ((O.1.valuation_le_one_iff _).2 (O.2.1 c))
  rwa [sub_add_cancel] at this

theorem finiteCentre_res_const (c : Qb p) : isResidueAtPlace O (algebraMap (Qb p) K c) c := by simp [isResidueAtPlace]

theorem finiteCentre_res_add {u u' : K} {c c' : Qb p} (h : isResidueAtPlace O u c) (h' : isResidueAtPlace O u' c') : isResidueAtPlace O (u + u') (c + c') := by
  have := O.1.valuation.map_add_lt h h'
  rwa [isResidueAtPlace, map_add, ← sub_add_sub_comm]

theorem finiteCentre_res_mul {u u' : K} {c c' : Qb p} (h : isResidueAtPlace O u c) (h' : isResidueAtPlace O u' c') : isResidueAtPlace O (u * u') (c * c') := by
  have e : u * u' - algebraMap (Qb p) K (c * c') =
      u * (u' - algebraMap (Qb p) K c') + algebraMap (Qb p) K c' * (u - algebraMap (Qb p) K c) := by
    rw [map_mul]
    ring
  rw [isResidueAtPlace, e]
  refine O.1.valuation.map_add_lt ?_ ?_ <;> rw [map_mul]
  · exact (mul_le_of_le_one_left' (finiteCentre_res_le h)).trans_lt h'
  · exact (mul_le_of_le_one_left' (finiteCentre_res_le (finiteCentre_res_const c'))).trans_lt h

theorem finiteCentre_res_uniq {u : K} {c c' : Qb p} (h : isResidueAtPlace O u c) (h' : isResidueAtPlace O u c') : c = c' := by
  have := O.1.valuation.map_sub_lt h' h
  rw [sub_sub_sub_cancel_left, ← map_sub, ramification_lt_one_iff, ← map_inv₀, map_eq_zero, sub_eq_zero] at this
  exact this.resolve_right fun h => h (O.2.1 _)

theorem finiteCentre_res_sum {ι : Type} (s : Finset ι) {u : ι → K} {c : ι → Qb p} (h : ∀ i, isResidueAtPlace O (u i) (c i)) :
    isResidueAtPlace O (∑ i ∈ s, u i) (∑ i ∈ s, c i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [isResidueAtPlace]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact finiteCentre_res_add (h i) ih

theorem finiteCentre_res_aeval {ι : Type} {u : ι → K} {c : ι → Qb p} (h : ∀ i, isResidueAtPlace O (u i) (c i))
    (P : MvPolynomial ι (Qb p)) : isResidueAtPlace O (MvPolynomial.aeval u P) (MvPolynomial.aeval c P) := by
  induction P using MvPolynomial.induction_on with
  | C a => simpa using finiteCentre_res_const a
  | add P Q hP hQ => simpa using finiteCentre_res_add hP hQ
  | mul_X P i hP => simpa using finiteCentre_res_mul hP (h i)

theorem finiteCentre_res_act (γ : RingAut K) (hγ : ∀ c, γ (algebraMap (Qb p) K c) = algebraMap (Qb p) K c)
    (hO : ∀ z, z ∈ O.1 ↔ γ z ∈ O.1) {u : K} {c : Qb p} (h : isResidueAtPlace O u c) : isResidueAtPlace O (γ u) c := by
  rw [isResidueAtPlace, ramification_lt_one_iff] at h ⊢
  rwa [← hγ, ← map_sub, ← map_inv₀, ← hO, map_eq_zero]
end Res

variable {X : Ctx p} {A : Arith X} {T : Pre0 A} 
  {O : Place (Qb p) T.KK}

end
end AbsoluteGrothendieck.LevelTower.Fi
