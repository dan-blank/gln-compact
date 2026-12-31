import AutomorphicForms.GeneralLinear.NumberFields.GaloisRepresentations.LanglandsGroupLocalParameters.Main

open NumberField Filter RamanujanSelberg
open GaussianFoundations LanglandsGroupTheory
open GaussianFoundations.Motives (Qbar)
open Automorphic (ind)
open Automorphic.Curve (extend)

noncomputable section
namespace GeneralLinearForms.Langlands

def Compact (D : LocalLanglandsTheory.Datum) : Prop := ∃ (G : Type) (_ : Group G) (_ : TopologicalSpace G) (_ : IsTopologicalGroup G) (_ : CompactSpace G) (_ : TopologicalSpace.MetrizableSpace G)
  (_ : T2Space G) (f : D.Z ≃ₜ* Multiplicative ℝ × G),
    (∀ (p : Nat.Primes) σ (n : ℤ) c, LocalLanglandsTheory.Deg (D.P p) p σ n → (f (D.w p σ * D.s p c)).1.toAdd = n * Real.log p) ∧
    (∀ u : ℂˣ, (f (D.ι u)).1.toAdd = Real.log (‖(u : ℂ)‖ ^ 2)) ∧ (f D.j).1.toAdd = 0

def split (Z : Flow) : Z ≃ₜ* Multiplicative ℝ × Z.ker where
  toFun z := (.ofAdd (Z.pos z), ⟨Z.phase z, Z.mem_ker.2 (Z.pos_phase z)⟩)
  invFun x := Z.real x.1.toAdd * x.2
  left_inv z := Z.real_mul_phase z
  right_inv x := by
    have : Z.pos (Z.real x.1.toAdd * x.2) = x.1.toAdd := by rw [Z.pos_mul, Z.pos_real, Z.mem_ker.1 x.2.2, add_zero]
    refine Prod.ext (congrArg Multiplicative.ofAdd this) (Subtype.ext ?_)
    change Z.phase _ = _
    rw [Z.phase_apply, this, Z.real_neg, inv_mul_cancel_left]
  map_mul' z z' := Prod.ext (congrArg Multiplicative.ofAdd (Z.pos_mul z z')) (Subtype.ext (map_mul Z.phase z z'))
  continuous_toFun := (continuous_ofAdd.comp Z.continuous_pos).prodMk (Z.continuous_phase.subtype_mk _)
  continuous_invFun := (Z.continuous_real.comp (continuous_toAdd.comp continuous_fst)).mul (continuous_subtype_val.comp continuous_snd)

section
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LanglandsGroupStatements GeneralLinearForms.Local GeneralLinearForms.Twisted GeneralLinearForms.Main.Top

theorem compact {M : Model} {dg : St_deg} {P : RealPlace M} {e he} (a : ∀ p g, M.Z.pos (M.j p g) = QuaternionForms.WeilGroup.deg g.1 * Real.log p)
    (b : ∀ w, M.Z.pos (P.ι w) = QuaternionForms.WeilReal.pos w) : Compact (datum dg P e he) := by
  refine ⟨M.Z.ker, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, split M.Z, fun p σ n c h => ?_, fun u => ?_, ?_⟩
  · obtain ⟨w, rfl, rfl⟩ := of_deg dg h
    change M.Z.pos (wOf M p _ * M.j p (1, _)) = _
    rw [wOf_res M dg, ← map_mul, a, Prod.fst_mul, mul_one]
  · refine (b (bar u)).trans ?_
    rw [QuaternionForms.WeilReal.pos, bar_val]
    congr 1
    rw [sq, ← Quaternion.normSq_eq_norm_mul_self, Quaternion.normSq_def', Complex.sq_norm, Complex.normSq_apply]
    simp; ring
  · refine (b quaternionJ₃).trans ?_
    simpa using pos_j_bar (u := 1) (t := 0) (by simp)

end

end GeneralLinearForms.Langlands
