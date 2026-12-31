import Mathlib
import Functoriality.Statements.RepresentationTheory.SimpleModules.JacobsonDensity
import Functoriality.Statements.AutomorphicForms.InducedModules.ModelComparison
import Functoriality.Statements.RealGroups.PrincipalSeries.UnitaryIrreducible
import Functoriality.Statements.RealGroups.StandardModules.BlockSwaps
import Functoriality.Statements.Statements.LanglandsQuotients.RealQuotients
import Functoriality.Statements.Statements.LanglandsQuotients.IrreducibilityStatements
import Functoriality.Statements.AutomorphicForms.InducedModules.OrthogonalProjection
import Functoriality.Statements.RealGroups.PrincipalSeries.ComplexMaximalSubmodule
import Functoriality.Statements.RealGroups.PrincipalSeries.ImagesFinitelyGenerated
import Functoriality.SmallRank.RealGroups.LanglandsClassification.Twisting
import Functoriality.SmallRank.RealGroups.LanglandsClassification.KSections
import Functoriality.Statements.RealGroups.StandardModules.Radical
import Functoriality.Statements.Adeles.ParabolicSubgroups.IwasawaDecomposition
import Functoriality.Statements.Adeles.ParabolicSubgroups.PlaceRestriction
import Functoriality.Statements.AutomorphicForms.InducedModules.Slices
import Functoriality.Statements.AutomorphicForms.InducedModules.SmoothFiniteFunctions
import Functoriality.Statements.RealGroups.StandardModules.ParabolicGenerators
import Functoriality.Statements.PadicGroups.ParabolicInduction.SphericalLine
import Functoriality.Statements.Assembly.AutomorphicRepresentations.Hypotheses
import Functoriality.Statements.AutomorphicForms.IsobaricSums.Admissibility
import Functoriality.Statements.RealGroups.PrincipalSeries.Casimir
import Functoriality.Statements.RealGroups.LanglandsQuotients.TranslationTuples
import Functoriality.Statements.RealGroups.PrincipalSeries.Multipliers
import Functoriality.Statements.HarmonicAnalysis.CompactAveraging.PolynomialDensity
import Functoriality.Statements.RepresentationTheory.SimpleModules.ProductSlices
import Functoriality.Statements.RealGroups.LanglandsQuotients.RegularCase
import Functoriality.Statements.RealGroups.LanglandsLemma.TwoBlockReduction
import Functoriality.Statements.RealGroups.PrincipalSeries.Pairing
import Functoriality.Statements.RealGroups.StandardModules.EqualExponents
import Functoriality.Statements.RealGroups.LanglandsQuotients.DualCoefficients
import Functoriality.Statements.RealGroups.PrincipalSeries.GraphLimits
import Functoriality.Statements.RealGroups.LanglandsQuotients.BlockExchange
import Functoriality.Statements.RealGroups.LanglandsQuotients.GeneralCase
section
open Matrix MeasureTheory Complex
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
noncomputable section
namespace InducedModule.DiscreteSeriesFourierCoeff
open SymplecticTransfer (rt)
open AutomorphicRepresentationsGL AutomorphicRepresentationsGL.BadulescuRenardClassification AutomorphicRepresentationsGL.Loc LocalHarmonicAnalysis.Lr LocalHarmonicAnalysis.Lr.D
theorem simple_principalSeries_of_re_eq {n : ℕ} (e : Fin n → ℕ) (u : Fin n → ℂ) {x : ℝ} (h : ∀ a, (u a).re = x) : InducedModule.Simp (PrincipalSeriesSubmodule₂ (ch e u)) :=
  ⟨principalSeries_ne_bot e u, fun _ le gk => principalSeries_simple_of_re_eq h le gk⟩
theorem n_eq {n : ℕ} {β : SymplecticTransfer.Blocks n} {a : Fin β.r → SymmetricPowerDeduction.RI × ℝ} (c : InducedModule.Card β a) (r : β.r = 1) : n = 1 ∨ n = 2 := by
  have i0 : Fin β.r := ⟨0, by omega⟩
  have s (x : Fin n) : β.blk x = i0 := Fin.ext (by have := (β.blk x).2; have := i0.2; omega)
  have h := c i0
  have e : Fintype.card (β.B i0) = n := by
    rw [Fintype.card_congr (Equiv.subtypeUnivEquiv s)]; simp
  rw [e] at h
  have d : ∀ y : SymmetricPowerDeduction.RI, y.dim = 1 ∨ y.dim = 2 := fun y => by rcases y with q | q <;> simp [SymmetricPowerDeduction.RI.dim]
  have := d (a i0).1
  omega
end InducedModule.DiscreteSeriesFourierCoeff
namespace InducedModule
open SymplecticTransfer (rt)
open AutomorphicRepresentationsGL AutomorphicRepresentationsGL.BadulescuRenardClassification AutomorphicRepresentationsGL.Loc LocalHarmonicAnalysis.Lr LocalHarmonicAnalysis.Lr.D InducedModule.DiscreteSeriesFourierCoeff
theorem dIrr : InducedModule.OneBlockAndEqualRealPartSimple := by
  refine ⟨fun n β a ε c r => ?_, fun n e u h => ?_⟩
  · rw [InducedModule.Flat.standardModule_eq_discreteSubmodule c ε]
    have gd := InducedModule.Flat.good c ε
    obtain rfl | rfl := n_eq c r
    · have : PD (fun i => (LocalHarmonicAnalysis.Lr.G.InducingCharacterData β a ε i).1) (fun i => (LocalHarmonicAnalysis.Lr.G.InducingCharacterData β a ε i).2) (InducedModule.Flat.AA β) (InducedModule.Flat.kap β a) =
          PrincipalSeriesSubmodule₂ (ch (fun i => (LocalHarmonicAnalysis.Lr.G.InducingCharacterData β a ε i).1) (fun i => (LocalHarmonicAnalysis.Lr.G.InducingCharacterData β a ε i).2)) := by
        refine _root_.le_antisymm (fun f h => h.1) fun f h => ⟨h, fun q => ?_⟩
        have := q.h; have := q.a.2; have := q.b.2; omega
      rw [this]
      exact simple_principalSeries_of_re_eq _ _ (x := (LocalHarmonicAnalysis.Lr.G.InducingCharacterData β a ε 0).2.re) fun i => by rw [Subsingleton.elim i 0]
    · let p : Adj 2 := ⟨0, 1, rfl⟩
      have hp : p ∈ InducedModule.Flat.AA β := Fin.ext (by
        have := (β.blk 0).2; have := (β.blk 1).2; omega)
      refine ⟨discreteSubmodule_ne_bot gd hp (principalSeries_ne_bot _ _), fun N le gk => ?_⟩
      by_cases z : N = ⊥
      · exact .inl z
      · obtain ⟨f, hf, y⟩ := (Submodule.ne_bot_iff _).1 z
        exact .inr (eq_discreteSubmodule_of_isGK_of_ne_zero gd hp le gk hf y)
  · rcases Nat.eq_zero_or_pos n with rfl | l
    · exact simple_principalSeries_of_re_eq e u (x := 0) fun a => a.elim0
    · exact simple_principalSeries_of_re_eq e u (x := (u ⟨0, l⟩).re) fun a => h a _
end InducedModule
end
end
section
namespace InducedModule
theorem langlandsLemmaTwoBlocks_holds : LanglandsLemmaTwoBlocks := asLqs evOn tensorUniqueMaximalStable_holds umO
theorem regU : PeelableUniqueMaximalSubmodule := regularUniqueQuotientImplication_holds (translationCoreImplication_holds casimirScalarAction_holds) principalSeriesMultipliers_holds evOn umO dIrr langlandsLemmaTwoBlocks_holds
end InducedModule
end
section
namespace InducedModule
theorem limZ : SubmoduleCoefficientsNoLeadingTerm := langlands_lemma_of_two_block_reduction evOn tensorUniqueMaximalStable_holds umO
theorem simD : SimpleOfHermitianDualSimple := asSd pairg
theorem ontoA : StandardModulePermutationOnto := blockExchangeOntoImplication_holds discreteSeriesSignFlip_holds (twoBlockExchangeOfSimplicity_holds regU dIrr simD (asTw dIrr limZ) blockSwapLimit_holds discreteSeriesSignFlip_holds)
theorem uAll_of (H : Multiset (SymmetricPowerDeduction.RI × ℝ) → Prop) (h : ∀ φ ψ, ψ ≤ φ → H φ → H ψ) (t : TemperedIrreducibility H) : UniqueIrreducibleQuotients H :=
  (uniqueQuotientImplication_holds regU langlandsLemmaTwoBlocks_holds simD discreteSeriesSignFlip_holds ontoA).2 H h t
end InducedModule
end
