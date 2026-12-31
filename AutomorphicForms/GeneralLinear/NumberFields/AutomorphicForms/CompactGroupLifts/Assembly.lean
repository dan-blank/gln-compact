import AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.CompactGroupLifts.SliceStatements
import AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.CompactGroupLifts.Statement
import AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.Towers.Defs
import AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.Towers.Statement
import AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.Towers.Induction
import AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.Towers.LiftStatement
import AutomorphicForms.GeneralLinear.Assembly.Theorems.AllNumberFields

open NumberField Filter RamanujanSelberg Matrix

noncomputable section
namespace GeneralLinearForms.Local
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LanglandsGroupStatements GeneralLinearForms.Link GeneralLinearForms.Main.Top

theorem exactUnramifiedLifts_of_lemmas (l4 : St_lr) (l5 : InverseRootsTwistInduction) (l6 : St_refl) (l7 : St_cmp) (l8 : St_tr) (l9 : St_place) (l10 : St_const) (l11 : St_lifts) : ExactUnramifiedLifts :=
  fun F K _ _ ev wi mt au =>
    have aQ := l4 ℚ fun g => ((rationalFieldConclusion_holds F.toFrame).2.1.1 g).2.2.2.1
    have aK := l4 K fun g => (ev.1 g).2.2.2.1
    let ⟨X, hX⟩ := F.slices K
    l11 l8 (l10 l8) K _ (F.level K) (l9 l5 l8 (l7 l6 aQ) K _ _ X hX aK (((l5 K).2 aK).2 aQ wi)
      fun e he => mt ∅ _ ⟨he, fun v _ _ hz => Multiset.mem_singleton.1 hz ▸ (s_chr K).norm e he v⟩) aK ev mt au

theorem exactLifts (e : ExactUnramifiedLifts) (F : FrameX) (K : Type) [Field K] [NumberField K] (i : WeakInduction ℚ K) (b : WeakBaseChange ℚ K) (ev : Main.Everywhere K) : ExactLifts K :=
  have r := ((endAll F.toFrame3 K).1 i b).1
  have mt : ∀ S c, IsUnimodularCuspidalOff S c → F.RepK K c := fun _ c h => (r c).2 h.wa
  have au := FunctorialLifts₂.autK F.toFrame3 K mt fun α => (r α).1
  fun s f hf => ⟨(FunctorialLifts₂.lifts (dirichletMeanRulesImplication_holds s_chr K) (s_chr K) ev au s f hf).1, e F K ev i mt au s f hf⟩

end GeneralLinearForms.Local
