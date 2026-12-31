import AnabelianGeometry.AbsoluteGrothendieckConjecture.TraceDistribution.CrossedHomomorphisms.SurfaceSystem
import ForMathlib.Compatibility.MemLp
import AnabelianGeometry.AbsoluteGrothendieckConjecture.TraceDistribution.CrossedHomomorphisms.AugmentationIdealSpan
import AnabelianGeometry.AbsoluteGrothendieckConjecture.TraceDistribution.CrossedHomomorphisms.LevelReduction
import AnabelianGeometry.AbsoluteGrothendieckConjecture.TraceDistribution.WeightEndomorphism.LargerPowers
import AnabelianGeometry.AbsoluteGrothendieckConjecture.TraceDistribution.PadicAlgebra.BinomialEstimate

namespace AbsoluteGrothendieck.SecondMomentModules.Mod
open Polynomial AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules AbsoluteGrothendieck.SecondMomentDistributions.MM
noncomputable section
variable (p : ℕ) [Fact p.Prime]

section Aut
variable {F : Type} [Group F] [TopologicalSpace F]

theorem exists_hom_dual_surfaceGenerators {V : Subgroup F} {g : ℕ} {a b : Fin g → V} (hS : SurfSys p V g a b)
    (j : Fin (g + g)) : ∃ l : F → ℤ_[p], IsHom p V l ∧
      ∀ k, l (surfaceGenerators a b k) = if k = j then 1 else 0 := by
  classical
  obtain ⟨l, hl, hle⟩ := exists_isHom_of_isAbelianPPowerBasis p (gen_of_surf p hS)
    (Sum.elim (fun i => if Fin.castAdd g i = j then (1 : ℤ_[p]) else 0)
      (fun i => if Fin.natAdd g i = j then (1 : ℤ_[p]) else 0))
  refine ⟨l, hl, fun k => ?_⟩
  induction k using Fin.addCases with
  | left i =>
    have := hle (.inl i)
    simp only [Sum.elim_inl] at this
    simp only [surfaceGenerators, Fin.append_left]
    exact this
  | right i =>
    have := hle (.inr i)
    simp only [Sum.elim_inr] at this
    simp only [surfaceGenerators, Fin.append_right]
    exact this

end Aut

end
end AbsoluteGrothendieck.SecondMomentModules.Mod
