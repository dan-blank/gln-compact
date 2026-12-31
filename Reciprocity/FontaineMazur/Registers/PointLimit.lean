import Reciprocity.FontaineMazur.Registers.Limit
import Reciprocity.FontaineMazur.Registers.Model
import Reciprocity.FontaineMazur.Ground.Limit.Pairing

noncomputable section

open Filter Topology Discrete MetricLattice CatZeroCone EuclideanCone ModP FontaineMazurTheory.Registers
open scoped NNReal RealInnerProductSpace

namespace FontaineMazurTheory

variable {Λ Λ' : DepthSpace} {G : Ground Λ} {G' : Ground Λ'} {Ω A B α : Type} [Finite Ω] [Nonempty Ω] [Finite A]
  [Nonempty A] [Finite B] [Nonempty B]

theorem Registers.exists_norm_point_le (z : PartitionProfile) :
    ∃ C, ∀ {Λ : DepthSpace} (G : Ground Λ) [Registers G], ‖point (G := G) z‖ ≤ C := by
  obtain ⟨g, ξ, rfl⟩ := z.exists_eq
  simp only [← smul_point, norm_group_smul]
  induction ξ using Finsupp.induction_linear with
  | zero => exact ⟨0, fun G _ => by simp [PartitionProfile.ofCoeffs_zero, point_zero]⟩
  | add ξ η h k =>
    obtain ⟨C, h⟩ := h
    obtain ⟨C', k⟩ := k
    exact ⟨C + C', fun G _ => by grw [point_add, norm_coneAdd_le, h, k]⟩
  | single n a =>
    refine ⟨|a| * √(entropy (pattern {n})), fun G _ => ?_⟩
    have key (c : ℝ≥0) : ‖point (G := G) (.ofCoeffs (.single n c))‖ ≤ c * √(entropy (pattern {n})) := by
      grw [← norm_info_le (X := RealFiltration G.Sub) (isLocal_pattern {n})]
      rw [info_pattern, entropyCone_point, ← EuclideanCone.norm_smul, ← point_smul, ← PartitionProfile.ofCoeffs_smul,
        ← Finsupp.single_eq_indicator, Finsupp.smul_single, NNReal.smul_def, smul_eq_mul, mul_one]
    refine le_trans (le_of_eq ?_) (key (Real.nnabs a))
    obtain h | h := abs_choice a <;> rw [Real.coe_nnabs, h]
    rw [Finsupp.single_neg, (isOpposite_ofCoeffs _).norm_eq]

namespace Scales.GroundLimit

variable {ι : Type} {c : Scales ι} {Λs : ι → DepthSpace} {D : c.DepthLimit Λs Λ'} {H : ∀ i, Ground (Λs i)}
  (L : c.GroundLimit D H G') [∀ i, Registers (H i)]

class KeepsRegisters [Registers G'] : Prop extends L.KeepsPerms where
  point : ∀ z, L.FiltLim (fun i => Registers.point (G := H i) z) (Registers.point z)

theorem filtLim_perm [G'.Perms] [keeps : L.KeepsPerms] {x : ∀ i, RealFiltration (H i).Sub} {x'} (h : L.FiltLim x x')
    (g : LocalPerm) : L.FiltLim (fun i => g • x i) (g • x') := (keeps.perm g).filt h

theorem exists_keepsRegisters : ∃ _ : Registers G', L.KeepsRegisters := by
  let _ := L.perms
  have keeps := L.keepsPerms
  have has (z) : L.HasFiltLim fun i => point (G := H i) z := by
    obtain ⟨C, le⟩ := exists_norm_point_le z
    refine .of_steps (.of_tails_le_exp (C := 2 ^ 17 * C ^ 2 + 2) (.of_forall fun i a => (tail_le z a).trans ?_))
      fun a => .of_degGE (a := 0) (.of_forall fun i => by simpa using degGE_step z a)
    gcongr
    exacts [EuclideanCone.norm_nonneg _, le _]
  choose F lim using has
  let R : Registers G' :=
    { point := F
      degGE_step z := htLE_zero_iff_step.1 ((lim z).htLE_zero (.of_forall fun _ => htLE_point z))
      perm_step g z a := congr($((L.filtLim_perm (lim z) g).eq (lim _) (.of_forall fun _ => smul_point g z)).step a)
      rename_step f ξ a := congr($(((L.rename f).filt (lim _)).eq (lim _)
        (.of_forall fun _ => RealFiltration.ext (rename_step f ξ))).step a)
      point_smul a z := (lim _).eq ((lim z).smul a) (.of_forall fun _ => point_smul a z)
      point_add ξ η := (lim _).eq ((lim _).coneAdd (lim _)) (.of_forall fun _ => point_add ξ η)
      mean_point z := (lim z).mean_eq (.of_forall fun _ => mean_point z)
      norm_point_sq := tendsto_nhds_unique ((lim _).tendsto_norm.pow 2)
        (tendsto_nhds_of_eventually_eq (.of_forall fun _ => norm_point_sq))
      tail_le z r := by
        have eq {Λ} (G : Ground Λ) (x : RealFiltration G.Sub) (a) :
            layerCakeIntegrand val x.step a = val (x.step a) - if a ≤ 0 then 1 else 0 := by
          simp [layerCakeIntegrand, apply_ite val]
        have left : Tendsto (layerCakeIntegrand val (F z).step) (𝓝[<] r) (𝓝 (layerCakeIntegrand val (F z).step r)) := by
          simp only [funext (eq G' (F z))]
          refine ((continuous_val.tendsto _).comp ((F z).tendsto_step_nhdsLT r)).sub (tendsto_nhds_of_eventually_eq ?_)
          obtain h | h := le_or_gt r 0
          · exact eventually_nhdsWithin_of_forall fun a ha => by grind
          · exact ((lt_mem_nhds h).filter_mono nhdsWithin_le_nhds).mono fun a ha => by grind
        refine le_of_tendsto_of_tendsto_of_frequently left.abs
          ((show Continuous fun r => Real.exp (2 ^ 17 * ‖F z‖ ^ 2 + 2 - |r|) by fun_prop).continuousWithinAt)
          ((nhdsLT_basis r).frequently_iff.2 fun b lt => ?_)
        obtain ⟨a, h, mem⟩ := (MeasureTheory.Measure.dense_of_ae (lim z).stepLim.ae).exists_between lt
        refine ⟨a, mem, ?_⟩
        rw [eq]
        exact le_of_tendsto_of_tendsto' ((L.tendsto_val h).sub_const _).abs
          (((((lim z).tendsto_norm.pow 2).const_mul _).add_const _).sub_const _).rexp
          fun i => eq (H i) .. ▸ tail_le z a }
  exact ⟨R, { perm := keeps.perm, point := lim }⟩

variable [Registers G'] [keeps : L.KeepsRegisters]

abbrev PointLim (x : ∀ i, Point (H i) Ω) (x' : Point G' Ω) : Prop := L.FiltLim (fun i => (x i).filt) x'.filt

variable {L} {x : ∀ i, Point (H i) A} {x' : Point G' A} {y : ∀ i, Point (H i) B} {y' : Point G' B}

theorem PointLim.read (h : L.PointLim x x') (P : Placement A) : L.FiltLim (fun i => (x i).read P) (x'.read P) :=
  L.filtLim_perm h _

theorem PointLim.sum (h : L.PointLim x x') (k : L.PointLim y y') : L.PointLim (fun i => (x i).sum (y i)) (x'.sum y') :=
  (h.read _).coneAdd (k.read _)

end Scales.GroundLimit

end FontaineMazurTheory
