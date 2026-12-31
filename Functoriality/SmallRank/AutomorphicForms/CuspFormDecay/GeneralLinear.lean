import Functoriality.SmallRank.AutomorphicForms.CuspFormDecay.Abstract
import Functoriality.SmallRank.AutomorphicForms.CuspFormDecay.Symplectic
import Functoriality.SmallRank.AutomorphicForms.CuspFormSeparation.NormOneProjection
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology Pointwise
open scoped ENNReal
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace LocalHarmonicAnalysis.CuspFormDecay
open SymplecticTransfer AdelicSymplecticBasics EisensteinContinuation.K EisensteinContinuation.C AdelicThetaCover
variable {ι : Type} [Fintype ι] [DecidableEq ι] [LinearOrder ι] {n : ℕ}
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F] {S0 : Finset (Pl F)}
def θL : AdelicGL F S0 ι →* ((v : S0) → GL ι (Fv F v.1)) × GL ι (Af F S0) :=
  (MonoidHom.pi fun v => GeneralLinearGroup.map (prS v)).prodMap (MonoidHom.id _)
theorem nhds_L : Tendsto id (comap (fun g : AdelicGL F S0 ι => (matL g, θL g)) (𝓝 (matL (1 : AdelicGL F S0 ι), 1))) (𝓝 1) := by
  set 𝓕 := comap (fun g : AdelicGL F S0 ι => (matL g, θL g)) (𝓝 (matL (1 : AdelicGL F S0 ι), 1))
  have t0 : Tendsto (fun g : AdelicGL F S0 ι => (matL g, θL g)) 𝓕 (𝓝 (matL (1 : AdelicGL F S0 ι), 1)) := tendsto_comap
  obtain ⟨t1, t2⟩ := (Prod.tendsto_iff _ _).1 t0
  have o1 : ∀ w, of (matL (1 : AdelicGL F S0 ι) w) = 1 := fun w => Matrix.ext fun a b => by
    simp only [matL, of_apply, Prod.fst_one, Units.val_one, one_apply]; split_ifs <;> rfl
  have t3 : Tendsto (fun g : AdelicGL F S0 ι => matL g⁻¹) 𝓕 (𝓝 (matL (1 : AdelicGL F S0 ι))) := tendsto_pi_nhds.2 fun w => by
    have c : ContinuousAt (Inv.inv : Matrix ι ι ℝ → _) 1 := continuousAt_matrix_inv _ (by
      rw [det_one]; exact NormedRing.inverse_continuousAt (1 : ℝˣ))
    have a : Tendsto (fun g : AdelicGL F S0 ι => of (matL g w)) 𝓕 (𝓝 1) := o1 w ▸ tendsto_pi_nhds.1 t1 w
    have b := c.tendsto.comp a
    rw [inv_one, ← o1 w] at b
    refine b.congr fun g => Matrix.inv_eq_left_inv ?_
    rw [← o1 w, ← inv_mul_cancel g, archimedeanEntries_mul]; rfl
  have k : ∀ f : AdelicGL F S0 ι → AdelicGL F S0 ι, Tendsto (fun g => matL (f g)) 𝓕 (𝓝 (matL (1 : AdelicGL F S0 ι))) →
      Tendsto (fun g => θL (f g)) 𝓕 (𝓝 1) → Tendsto (fun y => (f y).1.val) 𝓕 (𝓝 1) := fun f h1 h2 => by
    refine tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 fun j => (Prod.tendsto_iff _ _).2
      ⟨tendsto_pi_nhds.2 fun w => ?_, tendsto_pi_nhds.2 fun v => ?_⟩
    · exact tendsto_pi_nhds.1 (tendsto_pi_nhds.1 (tendsto_pi_nhds.1 h1 w) i) j
    · have := ((gl_entry_cont i j).tendsto _).comp (tendsto_pi_nhds.1 ((continuous_fst.tendsto _).comp h2) v)
      convert this using 2
      · rfl
      simp only [Units.val_one, one_apply, Prod.fst_one, Pi.one_apply]; split_ifs <;> rfl
  refine (Prod.tendsto_iff _ _).2 ⟨gl_closedEmb.isInducing.tendsto_nhds_iff.2 ((Prod.tendsto_iff _ _).2
    ⟨k id t1 t2, k (·⁻¹) t3 (by simpa using t2.inv)⟩), (continuous_snd.tendsto (1 : ((v : S0) → GL ι (Fv F v.1)) × GL ι (Af F S0))).comp t2⟩
end LocalHarmonicAnalysis.CuspFormDecay
end
end
section
open NumberField
namespace LocalHarmonicAnalysis
open SymplecticTransfer AdelicSymplecticBasics
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F] {S0 : Finset (Pl F)} {n : ℕ}
theorem cuspForm_rapid_decay_symplectic (m : SymplecticMeasureData F S0 n) (hn : 1 ≤ n) (hs : EisensteinContinuation.C.SymplecticReductionTheory (F := F) S0 n) : SymplecticCuspidalDecay m := CuspFormDecay.symplectic_cuspForm_decay m hn hs
theorem l2Mod (m : SymplecticMeasureData F S0 n) : CuspidalL2LocallyModerate m := CuspFormDecay.l2Mod m
theorem smG (m : SymplecticMeasureData F S0 n) (hn : 1 ≤ n) (hs : EisensteinContinuation.C.SymplecticReductionTheory (F := F) S0 n) : SmG m := CuspFormDecay.smG m hn hs
end LocalHarmonicAnalysis
end
