import AutomorphicForms.GeneralLinear.NumberFields.LFunctions.RankinSelbergPairs.InjectivityStatement
import AutomorphicForms.GeneralLinear.NumberFields.LFunctions.GodementJacquet.Theorem

open RamanujanSelberg

namespace GeneralLinearForms.Pairs
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LanglandsGroupStatements GeneralLinearForms.Local GeneralLinearForms.Link GeneralLinearForms.MainTheorems₃ GeneralLinearForms.GodementJacquetLocalFactors
variable (K : Type) [Field K] [NumberField K] [RankinSelbergDefinitions.AdeleTopologyProperties K]

theorem correspondence {R : Family} (l : Locality K R) (i : Injectivity K R) : Correspondence K R :=
  fun n hn φ φ' hφ hφ' v V V' _ _ _ _ π π' j j' p t c c' pl => ⟨i n hn φ φ' hφ hφ' v V V' π π' j j' p t c c' pl, fun ⟨e⟩ =>
    l n hn φ φ' hφ hφ' v V π j (j' ∘ₗ e.toLinearEquiv.toLinearMap) c ⟨c.irr, fun h x g => by
      have := LinearMap.congr_fun (e.isIntertwining' h) x
      simp only [LinearMap.comp_apply] at this ⊢
      rw [← c'.comm]; exact congrFun (congrArg j' this) g, fun x hx => c'.cl _ (by simpa using hx)⟩ p t pl⟩

end GeneralLinearForms.Pairs
