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
section abs
variable {G X Y : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [AddCommGroup X] [Module ℂ X]
  [AddCommGroup Y] [Module ℂ Y] (C : Subgroup G) [CompactSpace C] {ρ : Representation ℂ G Y} (R : G → X →ₗ[ℂ] X)
theorem avg_fam (hs : Smooth ρ) {m : ℕ} (y : Fin m → Y) : ∃ (l : ℕ) (t : Fin (l + 1) → C),
    ∀ i, ∀ k ∈ C, ρ k (∑ a, ρ (t a).1 (y i)) = ∑ a, ρ (t a).1 (y i) := by
  have hf : FSmooth (fun (g : G) (i : Fin m) => ρ g (y i)) := by
    have : {h : G | rt h (fun (g : G) (i : Fin m) => ρ g (y i)) = fun g i => ρ g (y i)} = ⋂ i, {h | ρ h (y i) = y i} := by
      ext h
      simp only [Set.mem_setOf_eq, Set.mem_iInter]
      refine ⟨fun e i => by simpa [rt] using congrFun (congrFun e 1) i, fun e => ?_⟩
      funext g i
      simp [rt, e i]
    unfold FSmooth
    rw [this]
    exact isOpen_iInter_of_finite fun i => hs (y i)
  obtain ⟨l, t, ht⟩ := SymplecticTransfer.LF.avg C hf
  refine ⟨l, t, fun i k hk => ?_⟩
  have := congrFun (congrFun (ht k hk) 1) i
  simpa [rt, Finset.sum_apply] using this
end abs
end InducedModule.SphericalLine₃
end
end
section
open NumberField Matrix Filter
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace InducedModule.SphericalLine₃
open SymplecticTransfer (rt rtL IntegralGLSubgroup)
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk
open AutomorphicRepComparison (Fa IsAdelicLieCompactSubmodule Fin' fin)
open RamanujanSelberg (GK Pl)
open AutomorphicRepresentationsGL.Loc (Kf mem_Kf cp cp_jF_snd localComponent_finiteEmbedding_of_ne₂ eventually_localComponent_mem_integral₂)
open LocalHarmonicAnalysis.NumberFieldFlath (ArchimedeanMaximalCompactGL mem_KA')
variable {K : Type} [Field K] [NumberField K] {n : ℕ} {S : Finset (Pl K)}
theorem rt_rt_eq_rt_mul (x y : GK K n) (f : Fa K n) : rt x (rt y f) = rt (x * y) f := by
  ext g; simp [rt, mul_assoc]
theorem p_j (v : Pl K) (g) : finitePlaceProjection (n := n) v (finitePlaceEmbeddingGL v g) = g := cp_jF_snd v g
theorem p_j' {v w : Pl K} (h : w ≠ v) (g) : finitePlaceProjection (n := n) w (finitePlaceEmbeddingGL v g) = 1 := localComponent_finiteEmbedding_of_ne₂ h g
theorem finite_place_commute_of_proj_eq_one (v : Pl K) (g) {x : GK K n} (h : finitePlaceProjection v x = 1) : finitePlaceEmbeddingGL v g * x = x * finitePlaceEmbeddingGL v g := ((placeStructure_holds K).2 v).commuteOfEqOne₂ n g x h
theorem rt_mem_of_stb_of_fst_eq_one {V : Submodule ℂ (Fa K n)} (h : IsAdelicLieCompactSubmodule V) {x : GK K n} (h1 : x.1 = 1) {φ} (hφ : φ ∈ V) : rt x φ ∈ V := by
  rw [show x = (1, x.2) from Prod.ext h1 rfl]; exact (h φ hφ).2.2 _
end InducedModule.SphericalLine₃
end
end
