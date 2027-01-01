import AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.PotentialAutomorphy.FromGeometry
import GaussianModel.FormsAsCovers.MainTheorem.MainTheorem.Main

theorem GeneralLinearForms.Descent.conclusionsOfTransfersAndPotential₂ : GeneralLinearForms.Descent.ConclusionsOfTransfersAndPotential :=
  GeneralLinearForms.Descent.conclusionsOfTransfersAndPotential_of_geometry fun _ _ _ _ _ f h a => by apply FormsAsCovers.Summit.Main.geometry <;> assumption

open NumberField RamanujanSelberg

namespace GeneralLinearForms.MainTheorems₃
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LanglandsGroupStatements GeneralLinearForms.Link GeneralLinearForms.Local GeneralLinearForms.Twisted GeneralLinearForms.Descent

variable (t : AdelicTransferComparison.Transfers) (pot : Potential)
include t pot

theorem core : Core := by
  have w := (AdelicTransferComparison.toBoth t).2
  obtain ⟨-, bare⟩ := seamedBare t
  have cy := FormsAsCovers.Close.cyclotomic
  have I2 : AutomorphicGLn.Statement.IsImaginaryQuadratic GaussianRationalField := FormsAsCovers.Close.isImaginaryQuadratic
  have : IsTotallyComplex GaussianRationalField := IsCyclotomicExtension.Rat.isTotallyComplex (n := 4) GaussianRationalField (by norm_num)
  have hG : A.Geo := fun _ _ _ _ _ f h a => by apply FormsAsCovers.Summit.Main.geometry <;> assumption
  exact toCore t (fun K _ _ => ⟨(w ℚ K).1, ((bare ℚ).2.2.2.2 K).2⟩)
    (fun n hn f => hG GaussianRationalField n f hn (allowedExponents_of_halfIntegral_exponents GaussianRationalField I2.degree (G.tI (bare GaussianRationalField).1) n (by omega) f)) pot

end GeneralLinearForms.MainTheorems₃
