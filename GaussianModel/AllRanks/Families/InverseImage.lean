import GaussianModel.AllRanks.Families.SectionDimensions
import GaussianModel.AllRanks.LefschetzLift.Defs

noncomputable section

namespace Grand

open RamanujanBound Submodule
open scoped TensorProduct

variable {E R M : Type} [AddCommGroup E] [Module ℚ E] [Ring R] [BigLength R] [AddCommGroup M] [Module R M]

theorem ParametrisedFamilies.moduleLength_map {N : Type} [AddCommGroup N] [Module R N] (f : M →ₗ[R] N) (X : Submodule R M) :
    moduleLength R (X.map f) = moduleLength R (X ⧸ f.ker.comap X.subtype) := by
  rw [← f.range_domRestrict]; exact (moduleLength_congr (f.domRestrict X).quotKerEquivRange).symm

variable (R) in
def ParametrisedFamilies.gauge : QuaternionForms.Gauge R where
  of X Y := moduleLength R (X.map Y.mkQ)
  map_left f X Y := by rw [← map_comp, moduleLength_map, moduleLength_map, LinearMap.ker_comp, ker_mkQ, ker_mkQ]
  sup_left X X' Y := by
    have e : (X ⊔ X').map (X ⊔ Y).mkQ = X'.map (X ⊔ Y).mkQ := by
      rw [Submodule.map_sup, LinearMap.le_ker_iff_map.1 (le_sup_left.trans (ker_mkQ _).ge), bot_sup_eq]
    rw [moduleLength_eq_add_quotient ((X.map Y.mkQ).comap ((X ⊔ X').map Y.mkQ).subtype), moduleLength_congr (comapSubtypeEquivOfLe (map_mono le_sup_left)), ← e]
    congr 1
    rw [← ker_mkQ (X.map Y.mkQ), ← moduleLength_map, ← map_comp, moduleLength_map, moduleLength_map, LinearMap.ker_comp, ker_mkQ, ker_mkQ, comap_map_mkQ, sup_comm Y]
  eq_zero l := by rw [LinearMap.le_ker_iff_map.1 (l.trans (ker_mkQ _).ge), moduleLength_of_subsingleton]
  le_of_fg {_ _ _ X Y _} h := by
    have e : X = ⨆ Z : {Z // Z ≤ X ∧ Z.FG}, Z.1 := le_antisymm
      (fun x m => mem_iSup_of_mem ⟨R ∙ x, by simpa, fg_span_singleton x⟩ (mem_span_singleton_self x)) (iSup_le (·.2.1))
    rw [e, Submodule.map_iSup, moduleLength_iSup_of_directed fun a b => ⟨⟨_, sup_le a.2.1 b.2.1, a.2.2.sup b.2.2⟩, map_mono le_sup_left, map_mono le_sup_right⟩]
    exact iSup_le fun Z => h _ Z.2.1 Z.2.2

@[simp] theorem ParametrisedFamilies.gauge_bot (X : Submodule R M) : gauge R X ⊥ = moduleLength R X :=
  (moduleLength_congr (equivMapOfInjective _ (LinearMap.ker_eq_bot.1 (ker_mkQ ⊥)) X)).symm

end Grand
