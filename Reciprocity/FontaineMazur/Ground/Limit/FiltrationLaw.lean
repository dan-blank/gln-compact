import Reciprocity.FontaineMazur.Ground.Limit.Pairing
import Reciprocity.FontaineMazur.Ground.Limit.ConstantFamilies
import Reciprocity.FontaineMazur.Ground.Product.WeightLaw.Gaussian

noncomputable section

open Set Filter Topology MeasureTheory MetricLattice CompleteMetricLattice RealFiltration
open scoped NNReal RealInnerProductSpace CatZeroCone

namespace FontaineMazurTheory.Scales

variable {ι : Type} {c : Scales ι} {Λ' : DepthSpace} {E' : Bundle Λ'} {a : ℝ}

section Law

variable {Λ : ι → DepthSpace} {D : c.DepthLimit Λ Λ'} {E : ∀ i, Bundle (Λ i)} {A : c.BundleLimit D E E'}
  {x : ∀ i, RealFiltration (E i).Sub} {x' : RealFiltration E'.Sub} {μ : Measure ℝ}

theorem UniformSq.of_law_eq (h : ∀ᶠ i in c.filter, (x i).law = μ) : c.UniformSq x := by
  obtain ⟨j, rfl⟩ := h.exists
  refine .of_tails_le (g := fun a => |layerCakeIntegrand val (x j).step a|) ?_ (h.mono fun i eq a => ?_)
  · exact (x j).integrable_mul.mono (aestronglyMeasurable_id.mul (x j).integrable_layerCakeIntegrand_val.abs.1)
      (by simp)
  · have dim : (E i).dim = (E j).dim := (x i).law_real_univ.symm.trans (eq ▸ (x j).law_real_univ)
    unfold layerCakeIntegrand
    split_ifs <;> simp [(law_eq_law_iff _ _).1 eq a, dim]

namespace BundleLimit.FiltLim

theorem law_eq_of_tendsto (h : A.FiltLim x x') [IsFiniteMeasure μ]
    (lim : ∀ᵐ a, Tendsto (fun i => val ((x i).step a)) c.filter (𝓝 (μ.real (Ici a)))) : x'.law = μ := by
  refine x'.law_eq fun a => ?_
  rw [h.1.val_step_eq lim, ofReal_measureReal]
  refine (ENNReal.tendsto_toReal (measure_ne_top μ (Ici a))).comp
    (tendsto_measure_of_tendsto_indicator_of_isFiniteMeasure _ μ (fun _ => measurableSet_Ici) fun t => ?_)
  obtain le | lt := le_or_gt a t
  · exact eventually_nhdsWithin_of_forall fun b (hb : b < a) => iff_of_true (hb.le.trans le) le
  · exact eventually_nhdsWithin_of_eventually_nhds <|
      (eventually_gt_nhds lt).mono fun b hb => iff_of_false hb.not_ge lt.not_ge

end BundleLimit.FiltLim

end Law

namespace BundleLimit

variable {Λ : DepthSpace} {D : c.DepthLimit (fun _ => Λ) Λ'} {E : Bundle Λ}
  (A : c.BundleLimit D (fun _ => E) E') (x y : RealFiltration E.Sub)

section

variable [c.IsBddBelow]

def filtrationInLimit : RealFiltration E'.Sub :=
  x.map ⟨⟨A.old, OrderHomClass.mono A.old⟩, fun S => A.val_constLimit S, TopHomClass.map_top A.old⟩

@[simp] theorem step_filtrationInLimit₂ (a : ℝ) : (A.filtrationInLimit x).step a = A.old (x.step a) := rfl

theorem filtLim_filtrationInLimit : A.FiltLim (fun _ => x) (A.filtrationInLimit x) :=
  ⟨fun _ _ => A.subLim_constLimit _, .of_law_eq (μ := x.law) (.of_forall fun _ => rfl)⟩

@[simp] theorem law_filtrationInLimit : (A.filtrationInLimit x).law = x.law := law_map ..

@[simp] theorem mean_filtrationInLimit : (A.filtrationInLimit x).mean = x.mean := mean_map ..

@[simp] theorem norm_filtrationInLimit : ‖A.filtrationInLimit x‖ = ‖x‖ := RealFiltration.norm_map ..

@[simp] theorem inner_filtrationInLimit : ⟪A.filtrationInLimit x, A.filtrationInLimit y⟫ = ⟪x, y⟫ :=
  (A.filtLim_filtrationInLimit x).inner_eq (A.filtLim_filtrationInLimit y) (.of_forall fun _ => rfl)

@[simp] theorem dist_filtrationInLimit : dist (A.filtrationInLimit x) (A.filtrationInLimit y) = dist x y :=
  tendsto_nhds_unique ((A.filtLim_filtrationInLimit x).tendsto_dist (A.filtLim_filtrationInLimit y)) tendsto_const_nhds

@[simp] theorem filtrationInLimit_zero : A.filtrationInLimit 0 = 0 := (A.filtLim_filtrationInLimit _).unique .zero

end

end BundleLimit

end FontaineMazurTheory.Scales
