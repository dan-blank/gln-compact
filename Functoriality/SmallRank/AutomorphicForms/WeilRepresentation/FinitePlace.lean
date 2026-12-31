import Functoriality.SmallRank.Adeles.AdelicGroups.IwasawaDecomposition
import Functoriality.SmallRank.Adeles.AdelicGroups.MatrixGroups
import Functoriality.SmallRank.AutomorphicForms.WeilRepresentation.HeisenbergAction
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
open scoped ENNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace SymplecticTransfer.GlobalWeilRepresentation
open AdelicSymplecticBasics
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F] {n : ℕ} {v : Pl F} {χ : AddChar (Fv F v) Circle}
variable (M : Mp n v χ)
theorem eq_s (h : OddUnram v χ) {x : M.G} (hx : M.pr x ∈ Kv n v)
    (h1 : (M.ω x (integralIndicatorSchwartz n v)).1 0 = 1) : ∃ k, x = M.s k := by
  obtain ⟨hK, -, -, hs⟩ := M.good h
  have hx' : M.pr x ∈ M.K' := by rw [hK]; exact hx
  refine ⟨⟨M.pr x, hx'⟩, (M.eq_or_eq_central_mul_of_proj_eq (M.projSection ⟨_, hx'⟩).symm).resolve_right fun e => ?_⟩
  rw [e, map_mul, Module.End.mul_apply, hs _ _ rfl, M.weilRep_central_eq_neg] at h1
  simp [integralIndicatorSchwartz, integralVectorIndicator] at h1
  norm_num at h1
theorem exists_eq_of_mem_integralGL_of_oddUnramified (h : OddUnram v χ) {a} (ha : a ∈ IntegralGLSubgroup v (Fin n)) : ∃ k, M.mt a = M.s k :=
  eq_s M h (by rw [M.proj_auxMap_eq]; exact siegelLevi_mem_Kv_iff.2 ha) (by
    rw [M.ω_m, (M.good h).2.2.1 _ (norm_det_integralGLSubgroup ha), norm_det_integralGLSubgroup ha]; simp [integralIndicatorSchwartz, integralVectorIndicator])
theorem exists_nt_eq_s_of_intM (h : OddUnram v χ) {b : Sym n _} (hb : IsIntegralMatrix₃ v b.1) : ∃ k, M.nt b = M.s k :=
  eq_s M h (by rw [M.proj_unipotentLift]; exact siegelUnipotent_mem_Kv_iff.2 hb) (by rw [M.ω_n]; simp [integralIndicatorSchwartz, integralVectorIndicator])
end SymplecticTransfer.GlobalWeilRepresentation
end
end
