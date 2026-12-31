import AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.LocalParameters.StepStatements
import AutomorphicForms.GeneralLinear.NumberFields.Statements.Parts.AllFieldsStatement
import AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.Towers.Defs
import AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.Towers.Statement
import AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.Towers.Induction
import AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.Towers.LiftStatement
import AutomorphicForms.GeneralLinear.NumberFields.LFunctions.RiemannHypothesis.GrandRiemannHypothesis
import AutomorphicForms.GeneralLinear.Assembly.Theorems.AllNumberFields

open RamanujanSelberg

namespace GeneralLinearForms.Local
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LanglandsGroupStatements

theorem endRec_of (M : Model) (r : St_rules) (n : PlaceMatchingStatement) (n' : ParameterListMatch) (pos : St_pos) (w : St_well) (g : St_good) (s : St_sph) (b : St_base) (u : St_uniq)
    (l : St_liftsRec) (l' : ExactLiftsAtFinitePlacesAllFields) : EndRec := by
  have r := r M
  have n := n' M r (n M r)
  have w := w pos M r n
  have g := g pos M r n w
  have b := b M r n w g
  have i : IsRec M.fam := ⟨fun K _ _ p t Y γ h => ?_, fun K _ _ p t v γ h hv => ?_, fun K E _ _ _ _ _ p t γ h => (b K E γ h).2 p t⟩
  · exact ⟨_, i, fun K _ _ => ⟨l M r n w g K (s M r n w g K), l' M r w K, s M r n w g K, fun R' i' => u pos (fun K _ _ =>
      ⟨fun γ h => ⟨((r K).1.full γ h).imp fun _ => And.left, fun E _ _ _ => (b K E γ h).1⟩, fun p t => ((n K).2 p t).1.imp fun v h => ⟨h, (((n K).2 p t).2 v h).1⟩⟩) _ R' i i' K⟩⟩
  · obtain ⟨φ, hφ⟩ := (M.aut K γ).1 ((r K).1.sat Y γ h).1
    obtain ⟨J, hJ⟩ := ((r K).2.2.2 p).1.hom t
    obtain ⟨ρ, c, un, e⟩ := ((r K).2.2.1.dim φ γ Y hφ h).1
    exact ⟨ρ.comp J.toMonoidHom, c.comp J.continuous, fun _ => un _, fun x => by rw [w K φ γ hφ]; exact (e _).trans (hJ φ x).symm⟩
  · obtain ⟨φ, hφ⟩ := (M.aut K γ).1 h
    rw [w K φ γ hφ]
    exact (((n K).2 p t).2 v hv).2 φ γ hφ

end GeneralLinearForms.Local
