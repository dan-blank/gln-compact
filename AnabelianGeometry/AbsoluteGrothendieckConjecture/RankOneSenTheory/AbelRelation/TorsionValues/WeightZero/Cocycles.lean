import AnabelianGeometry.AbsoluteGrothendieckConjecture.RankOneSenTheory.AbelRelation.TorsionValues.WeightZero.Statement
import AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataFromTilt.NormalizedTraces.Main
import AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataFromTilt.DifferentiableBasis.MatrixPower.UnitLogarithm
import AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataFromTilt.KummerCocycle.VanishingCocycle
import AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataFromTilt.KummerCocycle.CoboundaryOnKernel
import AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicGaloisTowers.StableExtensions.OpenSubgroups
import AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicGaloisTowers.RankOneLatticeBound.ConjugateVectors
import AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicGaloisTowers.CyclotomicTower.Main
import AnabelianGeometry.AbsoluteGrothendieckConjecture.RankOneSenTheory.AbelRelation.CoboundaryVanishing.LevelSubgroups

namespace AbsoluteGrothendieck.AbelRelationTateTwists.AbelRelation₅

open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.SenDataFromTilt.Arch Filter Topology

noncomputable section

variable {p : ℕ} [Fact p.Prime]

theorem cyclotomicChar_map_pow₂ (σ : padicInertiaSubgroup p) (j : ℕ) : inertiaCyclotomicCharVal p (σ ^ j) = inertiaCyclotomicCharVal p σ ^ j := by
  simp [inertiaCyclotomicCharVal, map_pow]

theorem mem_HH0 {σ : padicInertiaSubgroup p} (h : inertiaCyclotomicCharVal p σ = 1) : σ ∈ cyclotomicCharKer p :=
  MonoidHom.mem_ker.2 (Units.ext h)

theorem inertia_smul_eq_of_fixes_basis {M : IntermediateField (completedMaxUnramified p) ℂ_[p]} {r : ℕ}
    (b : Module.Basis (Fin r) (completedMaxUnramified p) M) (σ : padicInertiaSubgroup p)
    (h : ∀ i, σ • ((b i : M) : ℂ_[p]) = ((b i : M) : ℂ_[p])) (y : M) :
    σ • (y : ℂ_[p]) = y := by
  have e : (y : ℂ_[p]) = ∑ i, ((b.repr y i : completedMaxUnramified p) : ℂ_[p]) * ((b i : M) : ℂ_[p]) := by
    conv_lhs => rw [← b.sum_repr y]
    rw [IntermediateField.coe_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [IntermediateField.coe_smul, Algebra.smul_def]
    rfl
  rw [e, inertia_smul_sum_padicComplex]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [inertia_smul_mul_padicComplex, inertia_smul_eq_of_mem_completedMaxUnramified σ (b.repr y i).2, h i]

theorem exists_mem_norm_cyclotomicChar_sub_one_eq (H : Subgroup (padicInertiaSubgroup p)) (hH : IsOpen (H : Set (padicInertiaSubgroup p))) :
    ∃ (γ : padicInertiaSubgroup p) (l : ℕ), γ ∈ H ∧ 1 ≤ l ∧ ‖inertiaCyclotomicCharVal p γ - 1‖ = (p : ℝ) ^ (-(l : ℤ)) := by
  obtain ⟨M, hfd, -, hMU⟩ := AbsoluteGrothendieck.PadicGaloisTowers.InertiaCharacterIndependence.openSubgroupContainsFixer_holds p H hH
  have := hfd
  have : Module.Free (completedMaxUnramified p) M := Module.Free.of_divisionRing _ _
  obtain ⟨n1, hn1⟩ := AbsoluteGrothendieck.PadicGaloisTowers.TateBoundOpenSubgroup.basisImageVectorSet_stab (Module.finBasis (completedMaxUnramified p) M)
  obtain ⟨γ, hγb, hγ⟩ := AbsoluteGrothendieck.PadicGaloisTowers.TateBoundOpenSubgroup.exists_fixes_basis_norm_char_sub_one_eq (Module.finBasis (completedMaxUnramified p) M)
    (AbsoluteGrothendieck.PadicGaloisTowers.CyclotomicTower₂.onto_all p) hn1 (n := max n1 1) (le_max_left _ _) (le_max_right _ _)
  exact ⟨γ, max n1 1, hMU γ fun y hy => inertia_smul_eq_of_fixes_basis _ γ hγb ⟨y, hy⟩, le_max_right _ _, hγ⟩

end

end AbsoluteGrothendieck.AbelRelationTateTwists.AbelRelation₅
