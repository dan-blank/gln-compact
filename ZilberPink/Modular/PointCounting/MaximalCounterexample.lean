import Mathlib
import ZilberPink.Modular.PointCounting.Statement

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ZilberPinkModular.GL.StartMax

noncomputable section

open Filter Topology ZilberPinkModular.F ZilberPinkModular.GL

theorem loc_mono {n : ℕ} {T : ℕ → ℝ} {S S' : Seq n 0} (hs : IsSubsequenceOfSets S' S) :
    Loc T S ≤ Loc T S' := by
  intro μ hμ
  have hμ' : μ ∈ locSet T S := hμ
  show μ ∈ locSet T S'
  intro η hη
  obtain ⟨C, hC⟩ := hμ' η hη
  exact ⟨C, hC.mono fun m hm => by
    obtain ⟨c, hc⟩ := hm
    exact ⟨c, fun x hx => hc x (hs m hx)⟩⟩

theorem bigHasMaximalBigSubset_holds : ZilberPinkModular.GL.BigHasMaximalBigSubset := by
  intro n T S hS
  let K : Set ℕ := {k | ∃ S' : Seq n 0, IsSubsequenceOfSets S' S ∧ Big T S' ∧ Module.finrank ℚ (Loc T S') = k}
  have hne : K.Nonempty := ⟨_, S, fun _ => subset_rfl, hS, rfl⟩
  have hbdd : BddAbove K := by
    refine ⟨n, ?_⟩
    rintro k ⟨S', -, -, rfl⟩
    calc Module.finrank ℚ (Loc T S') ≤ Module.finrank ℚ (Fin n → ℚ) := Submodule.finrank_le _
      _ = n := Module.finrank_fin_fun ℚ
  obtain ⟨S', hs, hb, hk⟩ := Nat.sSup_mem hne hbdd
  refine ⟨S', hs, hb, fun S'' hs' hb' => ?_⟩
  have hle : Loc T S' ≤ Loc T S'' := loc_mono hs'
  have hfin : Module.finrank ℚ (Loc T S'') ≤ Module.finrank ℚ (Loc T S') := by
    rw [hk]
    exact le_csSup hbdd ⟨S'', fun m => (hs' m).trans (hs m), hb', rfl⟩
  exact (Submodule.eq_of_le_of_finrank_le hle hfin).symm

end

end ZilberPinkModular.GL.StartMax
