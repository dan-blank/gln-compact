import Functoriality.SmallRank.PadicGroups.GelfandKazhdan.BesselSupport
import Functoriality.SmallRank.LFunctions.LocalRankinSelberg.WhittakerCompleteness
import Functoriality.SmallRank.LFunctions.LocalSections.SphericalLine
import Functoriality.SmallRank.Assembly.AutomorphicComparison.LocalStatement
import Functoriality.Statements.Statements.LanglandsQuotients.IrreducibilityStatements
import Functoriality.Statements.AutomorphicForms.IrreducibleQuotient.Main
import Functoriality.Statements.Adeles.ParabolicSubgroups.PlaceRestriction
import Functoriality.Statements.AutomorphicForms.FiniteVectors.StableMain
import Functoriality.Statements.AutomorphicForms.FiniteVectors.Irreducible
import Functoriality.Statements.AutomorphicForms.InducedModules.SmoothFiniteFunctions
import Functoriality.Statements.AutomorphicForms.FiniteVectors.TestFunctions
import Functoriality.Statements.AutomorphicForms.CentralCharacter.DeterminantTwistGrowth
import Functoriality.Statements.AutomorphicRepresentations.KFiniteVectors
section
open scoped Classical
open Filter Topology
open AutomorphicComparison (Rp GLv)
open AdelicSymplecticBasics (Pl Fv)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace InducedModule.SphericalLine₃
open SymplecticTransfer LocalHarmonicAnalysis
section loc
variable {F : Type} [Field F] [NumberField F] {n : ℕ}
set_option synthInstance.maxHeartbeats 400000 in
theorem sph_line {w : Pl F} (ρ : Rp (GLv (Fin n) w)) (g : ρ.Good) (y y' : ρ.Y) (h0 : y ≠ 0)
    (h : ∀ u ∈ IntegralGLSubgroup w (Fin n), ρ.π u y = y) (h' : ∀ u ∈ IntegralGLSubgroup w (Fin n), ρ.π u y' = y') : ∃ a : ℂ, y' = a • y := by
  obtain ⟨𝒱, i, T, sj, e⟩ := LocalHarmonicAnalysis.Ja.exists_fn (n := n) (v := w) g.1 g.2
  have T0 : T ≠ 0 := fun z => i.2.1 ((Submodule.eq_bot_iff _).2 fun f hf => by
    obtain ⟨x, hx⟩ := sj ⟨f, hf⟩
    rw [z] at hx
    exact (congrArg Subtype.val hx).symm)
  have inj := e.inj g.2 T0
  have fx : ∀ y, (∀ u ∈ IntegralGLSubgroup w (Fin n), ρ.π u y = y) → ∀ u ∈ IntegralGLSubgroup w (Fin n), rt u (T y).1 = (T y).1 :=
    fun y h u hu => (congrArg Subtype.val (e u y trivial)).symm.trans (by rw [h u hu])
  obtain ⟨c, hc⟩ := LocalHarmonicAnalysis.GelfandKazhdan.sph_line' integralGLSubgroup_open LocalHarmonicAnalysis.GelfandKazhdan.isContinuousAntiInvolution_transpose LocalHarmonicAnalysis.GelfandKazhdan.transpose_mem_integralGL LocalHarmonicAnalysis.GelfandKazhdan.transpose_mem_doubleCoset i (T y).2 (T y').2
    (fun z => h0 (inj ((Subtype.ext z).trans (map_zero T).symm))) (fx y h) (fx y' h')
  exact ⟨c, inj (by rw [map_smul]; exact Subtype.ext hc)⟩
end loc
end InducedModule.SphericalLine₃
end
end
