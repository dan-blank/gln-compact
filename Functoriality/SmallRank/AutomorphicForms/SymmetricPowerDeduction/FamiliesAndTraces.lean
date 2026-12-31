import Functoriality.SmallRank.AutomorphicForms.SymmetricPowerDeduction.ParameterAlgebra
import Functoriality.SmallRank.LFunctions.DirichletSeriesPositivity.Gamma
section
open Filter Topology NumberField
namespace SymmetricPowerDeduction.FamiliesAndTraces
open Loc AutomorphicData
variable {W : AutomorphicData} {K F : TotallyRealSubfield}

theorem places_out (S : Finset (Pl K)) : DirichletSeriesPositivity.Places fun v : Out S => (qv v.1 : ℝ) :=
  DirichletSeriesPositivity.placesNF K.K {v | Sum.inl v ∈ S} (S.finite_toSet.preimage Sum.inl_injective.injOn)
theorem two_le_residueCard_real (v : TotallyRealFieldFinitePlace K) : (2 : ℝ) ≤ qv v := (places_out ∅).1 ⟨v, by simp⟩
instance : Infinite (TotallyRealFieldFinitePlace K) := by
  by_contra h
  have : Finite (TotallyRealFieldFinitePlace K) := not_infinite_iff_finite.1 h
  exact (places_out (K := K) ∅).2.2 Summable.of_finite
@[simp] theorem isobaricParameter_map_zero : isobaricParameter (0 : W.IsobaricSumRealShifts K) = 0 := by funext v; simp [isobaricParameter]
@[simp] theorem isobaricParameter_map_add (S T : W.IsobaricSumRealShifts K) : isobaricParameter (S + T) = isobaricParameter S + isobaricParameter T := by
  funext v; simp [isobaricParameter]
variable (H : Hyp W)
include H
omit H in
theorem ser_iff (S₀ : Finset (Pl K)) (c : TotallyRealFieldFinitePlace K → ℕ → ℝ) (s : ℝ) :
    Summable (DirichletSeriesPositivity.logEulerSeriesTerm (fun v : Out S₀ => (qv v.1 : ℝ)) (fun v k => c v.1 k) s) ↔
      Summable (term (fun v k => (c v k : ℂ)) S₀ s) := by
  rw [← Complex.summable_ofReal]
  refine Iff.of_eq (congrArg (fun f => Summable f) (funext fun x => ?_))
  simp only [DirichletSeriesPositivity.logEulerSeriesTerm, term]; push_cast
  rw [Complex.ofReal_cpow (by positivity)]; push_cast; rfl
omit H in
theorem serC_eq (S₀ : Finset (Pl K)) (c : TotallyRealFieldFinitePlace K → ℕ → ℝ) (s : ℂ) :
    DirichletSeriesPositivity.logEulerSeriesTermComplex (fun v : Out S₀ => (qv v.1 : ℝ)) (fun v k => c v.1 k) s
      = term (fun v k => (c v k : ℂ)) S₀ s := by
  funext x; simp [DirichletSeriesPositivity.logEulerSeriesTermComplex, term]

end SymmetricPowerDeduction.FamiliesAndTraces
end
section
open Filter Topology NumberField
namespace SymmetricPowerDeduction.FamiliesAndTraces
open Loc AutomorphicData
variable {W : AutomorphicData} {K F F' : TotallyRealSubfield}

structure Aux (W : AutomorphicData) : Prop where
  N : IfNice W
  R : IfReal W
  B : CuspidalBaseChangeExists₂ W
  l55 : PaddingLemma W
  isobaricComparison : IsobaricParameterComparison W

variable (H : Hyp W)
include H
end SymmetricPowerDeduction.FamiliesAndTraces
end
