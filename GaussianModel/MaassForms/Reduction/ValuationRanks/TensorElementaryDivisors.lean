import GaussianModel.MaassForms.Reduction.ValuationRanks.SmithForm
import Mathlib.MeasureTheory.Group.Convolution

namespace Maass.Reduction.ValuationRanks.Valuations
open GaussianFoundations Lin.Sub Filter Topology MeasureTheory
open GaussianFoundations.Places (val)
open Set (Iic Ioi univ)
noncomputable section

theorem measure_eq_of_lt {μ ν : Measure ℝ} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ s t, s < t → μ.real (Iic s) ≤ ν.real (Iic t) ∧ ν.real (Iic s) ≤ μ.real (Iic t)) : μ = ν := by
  have le {μ ν : Measure ℝ} [IsFiniteMeasure μ] [IsFiniteMeasure ν] (s) (h : ∀ t, s < t → μ.real (Iic s) ≤ ν.real (Iic t)) : μ (Iic s) ≤ ν (Iic s) := by
    refine (ge_of_tendsto (tendsto_measure_biInter_gt (μ := ν) (s := Iic) (a := s) (by simp) (by simp) ⟨s + 1, by simp⟩)
      (eventually_nhdsWithin_of_forall fun t l => by simpa [Measure.real] using h t l)).trans (measure_mono fun x m => ?_)
    exact le_of_forall_gt_imp_ge_of_dense (a₁ := x) (by simpa using m)
  exact μ.ext_of_Iic ν fun s => (le s fun t l => (h s t l).1).antisymm (le s fun t l => (h s t l).2)

theorem mem_prod_iff {L : Lin} {ι κ : Type} [Finite ι] [Finite κ] {P : Class L} {X : L.Sub ι} {Y : L.Sub κ} : P (X.prod Y) ↔ P X ∧ P Y :=
  ⟨fun h => ⟨by convert P.comap (f := .inl) h; ext; simp, by convert P.comap (f := .inr) h; ext; simp⟩, fun h => P.prod h.1 h.2⟩

variable {L : Lin} [World L] [Sheaves L] [Places L] {v : L.Place} {ι κ : Type} [Finite ι] [Finite κ] {s t : ℝ} (ϖ : Powers v)
  {a : L.Map ι κ} {τ : L.Map Unit Unit}

namespace Powers

def law (a : L.Map ι κ) : Measure ℝ := (ϖ.monotone_r a).stieltjesFunction.measure

instance : IsFiniteMeasure (ϖ.law a) := StieltjesFunction.isFiniteMeasure_of_forall_abs_le _ (C := Nat.card κ) fun s => by
  rw [Monotone.stieltjesFunction_eq, abs_of_nonneg ((ϖ.r_nonneg s a).trans ((ϖ.monotone_r a).le_rightLim le_rfl))]
  exact ((ϖ.monotone_r a).rightLim_le (lt_add_one s)).trans (ϖ.r_le_card ..)

def HasLaw (a : L.Map ι κ) (μ : Measure ℝ) : Prop := ∀ ⦃s t⦄, s < t → ϖ.r s a ≤ μ.real (Iic t) ∧ μ.real (Iic s) ≤ ϖ.r t a

theorem hasLaw (h : ϖ.r s a ≤ 0) : ϖ.HasLaw a (ϖ.law a) := fun u w l => by
  have m := ϖ.monotone_r a
  have p (s) := (ϖ.r_nonneg s a).trans (m.le_rightLim le_rfl)
  have : Tendsto m.stieltjesFunction atBot (𝓝 0) := tendsto_nhds_of_eventually_eq <| (eventually_lt_atBot s).mono fun _ l =>
    ((m.rightLim_le l).trans h).antisymm (p _)
  simp only [law, Measure.real, StieltjesFunction.measure_Iic _ this, sub_zero, Monotone.stieltjesFunction_eq, ENNReal.toReal_ofReal (p _)]
  exact ⟨m.le_rightLim l.le, m.rightLim_le l⟩

variable {ϖ} in
theorem HasLaw.eq {μ} [IsFiniteMeasure μ] (k : ϖ.HasLaw a μ) (h : ϖ.r s a ≤ 0) : ϖ.law a = μ := measure_eq_of_lt fun _ _ l =>
  let ⟨_, l, l'⟩ := exists_between l
  ⟨(ϖ.hasLaw h l).2.trans (k l').1, (k l).2.trans (ϖ.hasLaw h l').1⟩

theorem law_univ_le (h : ϖ.r s a ≤ 0) : (ϖ.law a).real univ ≤ rk a.range :=
  le_of_tendsto' ((ENNReal.tendsto_toReal (by simp)).comp (tendsto_measure_Iic_atTop (ϖ.law a))) fun t => (ϖ.hasLaw h (lt_add_one t)).2.trans (ϖ.r_le_rk ..)

theorem r_diag (h : ϖ.r t τ ≤ 0) : ϖ.r t (diag ι τ) = 0 := by rw [r, ← diag_smul, pol_diag h]

variable [HasCopies L]

theorem le_r_tens (i : Indep a.graph τ.graph) (s t) : ϖ.r s a * ϖ.r t τ ≤ ϖ.r (t + s) ((diag κ τ).comp a) := by
  obtain ⟨S, T, m, n, d, (oa : (On S).HasMap a), (oτ : (On T).HasMap τ)⟩ := i.exists_countable
  obtain ⟨c, oc, k⟩ := ϖ.exists_smith (OverConsts.top.off n) (a := a) ⟨trivial, On.mono oa d.subset_compl_right⟩ s
  obtain ⟨S, T, m, -, d, o, (oτ : (On T).HasMap τ)⟩ := (Indep.symm ⟨T, oτ, Class.prod _ (On.mono oa d.subset_compl_right) oc.2⟩).exists_countable
  obtain ⟨(oa : (On S).HasMap a), (oc : (On S).HasMap c)⟩ := mem_prod_iff.1 o
  replace oτ : (On Sᶜ).HasMap τ := On.mono oτ d.subset_compl_left
  obtain ⟨γ, ⟨-, (oγ : (On Sᶜ).HasMap γ)⟩, h⟩ := ϖ.exists_smith (OverConsts.top.off m) (a := τ) ⟨trivial, oτ⟩ t
  have comm := apply_diag (On.indep_compl (oc.comp oa) (oγ.comp oτ))
  let e := (diag ι (γ.comp τ)).comp (c.comp a)
  obtain ⟨e', q⟩ := exists_value (x := val v) (a := e) (by grw [pol_comp, pol_diag h.source, k.source]; simp)
  have idem : diag ι (γ.comp τ) * diag ι (γ.comp τ) = diag ι (γ.comp τ) := by rw [← map_mul]; congr 1; ext1; simp [h.inv]
  rw [← k.rk_source, ← h.rk_source, ← rk_inf_pow (On.indep_compl ((oc.comp oa).image (Class.top _)) ((oγ.comp oτ).image (Class.top _))), ← r_inv_smul]
  refine le_trans ?_ (le_pol (c := (diag ι (ϖ t • γ)).comp (ϖ s • c)) (g := e') (by simpa using h.zero.diag.comp k.zero) ?_)
  · rw [q.rk_eq fun u => (congrArg (diag ι (γ.comp τ)) (comm (c (a u)))).trans (by simpa [e, k.inv] using congr($idem (c (a u))))]
    refine rk_mono ?_; rintro _ ⟨m, n⟩; obtain ⟨u, -, rfl⟩ := Lin.Map.mem_image.1 m
    refine Lin.Map.mem_image.2 ⟨u, mem_top, funext fun j => ?_⟩
    obtain ⟨w, -, z⟩ := Lin.Map.mem_image.1 (mem_pow.1 n j)
    simp only [e, Lin.Map.comp_apply, diag_apply] at z ⊢; rw [← z, h.inv, z]
  · convert q using 1
    simp only [diag_smul, smul_comp, comp_smul, smul_smul]
    convert one_smul (Adic.Scalars L) e using 2
    · have := ϖ.ne_zero s; have := ϖ.ne_zero t; field_simp
    · ext1; simp [e, apply_diag (On.indep_compl oc oτ), ← Lin.Map.mul_eq_comp]

def Bounded (a : L.Map ι κ) : Prop := ∃ s t, ϖ.r s a ≤ 0 ∧ rk a.range ≤ ϖ.r t a

end Powers
end
end Maass.Reduction.ValuationRanks.Valuations
