import GaussianModel.SteinbergRankThree.Frames.TightSystems.JetBundle.ExactInclusions
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

noncomputable section

namespace SteinbergRankThree.Surface.Var
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology MeasureTheory Jets

variable {Ω : Lin} [Tensor Ω] [Complete Ω] [IsRich Ω] {G : HaarGroup} {P : Type} [MulAction G P] {ι κ : Type} [Finite ι] [Finite κ]
  {S : Surface Ω G P} (v : S.Var) {T T' : Frame Ω G P} {E E' α β ψ : Profile G} {N A B X : Ω.Sub ι} {ρ σ τ : ℝ}

theorem hasIntegral_jets {I : Type*} [MeasurableSpace I] {u : Label Ω I} {A : I → Ω.Sub ι} (m : T ∈ v.frames) (f : S.Fits T E)
    (h : u.HasIntegral A X) (c : u.In v.const.toClass) (o : u.In (On T.sitesᶜ)) (a : ∀ t, v.dom T (A t)) :
    u.HasIntegral (fun t => v.jets T E (A t)) (v.jets T E X) := by
  have d : u.In (v.dom T) := fun V => v.dom_const (c V) (o V)
  have off t : u.Off (v.jets T E (A t)) := fun V => by
    obtain ⟨R, r, s⟩ := h.apart t V
    sites [v.on_jets m f (a t) r, o V]
  refine h.of_mix (P := v.dom T) (.of_dist_le_mul fun X x Y y => ?_) d a (h.mem (v.closed_dom T) d a) rfl off fun n g k s => ?_
  · rw [v.dist_jets m f x y, ← S.exc_K f v.pt]
    exact mul_le_mul_of_nonneg_right (by simpa using (excess_le_dist₂ ..).trans (dist_le_card T.space (T.K v.pt E))) dist_nonneg
  have q := d.partition (f := g) (m := k)
  have x := q.mix fun i => a (s i)
  refine (eq_of_le_of_rk_le ((Partition.mix_le_iff' _).2 fun i => ?_) ?_).symm
  · have b := Class.pow (κ := ι) _ (q i)
    grw [← v.jets_mono m f (Class.inf _ (a _) b) x ((u.partition g k).inf_le_mix (fun i => A (s i)) i), v.jets_inf m f (a _) b,
      ← v.inf_le_jets m f (Class.pow _ (c.partition i)) b.2]
    have := v.jets_le T E (A (s i))
    order
  · rw [v.rk_jets m f x, Partition.rk_mix _ fun _ => Label.off_partition (h.off _), Partition.rk_mix _ fun _ => Label.off_partition (off _)]
    simp only [v.rk_jets m f (a _), mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, Partition.sum_rk, one_mul, Finset.mul_sum,
      mul_left_comm (T.unit * E.area), le_refl]

def _root_.SteinbergRankThree.IsEnergyMinimisingPair.resampleBelow (ρ : ℝ) (p : ℝ × ℝ) : ℝ := if ρ < p.1 then p.1 else ρ * p.2

@[fun_prop] theorem _root_.SteinbergRankThree.IsEnergyMinimisingPair.measurable_resampleBelow (ρ) : Measurable (IsEnergyMinimisingPair.resampleBelow ρ) :=
  .ite (measurableSet_lt measurable_const measurable_fst) measurable_fst (by fun_prop)

open Set in
theorem _root_.SteinbergRankThree.IsEnergyMinimisingPair.map_resampleBelow (p : 0 < ρ) (l : ρ ≤ 1) :
    ((volume.restrict (Ioc 0 1)).prod (volume.restrict (Ioc 0 1))).map (IsEnergyMinimisingPair.resampleBelow ρ) = volume.restrict (Ioc 0 1) := by
  ext s m
  have e : IsEnergyMinimisingPair.resampleBelow ρ ⁻¹' s = (s ∩ Ioi ρ) ×ˢ univ ∪ Iic ρ ×ˢ ((ρ * ·) ⁻¹' s) := by
    ext x
    by_cases h : ρ < x.1 <;> simp [IsEnergyMinimisingPair.resampleBelow, h, ← not_lt]
  have e₁ : Ioi ρ ∩ Ioc 0 1 = Ioc ρ 1 := by grind
  have e₂ : Iic ρ ∩ Ioc 0 1 = Ioc 0 ρ := by grind
  have e₃ : (ρ * ·) ⁻¹' s ∩ Ioc 0 1 = (ρ * ·) ⁻¹' (s ∩ Ioc 0 ρ) := by ext; simp [p, p.ne']
  rw [Measure.map_apply (by fun_prop) m, e, measure_union (by rw [Set.disjoint_left]; grind) (measurableSet_Iic.prod (m.preimage (by fun_prop)))]
  simp only [Measure.prod_prod, Measure.restrict_apply' measurableSet_Ioc, inter_assoc, e₁, e₂, e₃, univ_inter, Real.volume_Ioc, sub_zero,
    Real.volume_preimage_mul_left p.ne']
  rw [← mul_assoc, ← ENNReal.ofReal_mul p.le, abs_of_pos (inv_pos.2 p), mul_inv_cancel₀ p.ne', ENNReal.ofReal_one, one_mul, mul_one,
    ← measure_union (by rw [Set.disjoint_left]; grind) (m.inter measurableSet_Ioc)]
  congr 1; grind

theorem exists_isJets_pad {u : Label Ω ℝ} {R U : Set Site} (w : u.IsUniform) (k : u.In v.const.toClass) (r : (R ∪ U).Countable) (oU : u.In (On R))
    (d : Disjoint T.sites U) (d₁ : Disjoint (T.sites ∪ U) R) (m : T ∈ v.frames) (f : S.Fits T E') (g : S.Fits T α) (c : S.IsCell α.star)
    (e : S.IsCell E) (i : Margin α E E') (small : α.area ≤ E.area) (a : v.field A) (n : v.const N) (l : A ≤ N) (oA : On U A) (oN : On U N) :
    ∃ (B : _) (Q : Ω.Sub Unit), v.IsJets E (N ⊓ T.space.pow ι ⊓ (A ⊔ (T.K v.pt α).pow ι)) B ∧ v.const Q ∧ On (T.sites ∪ R ∪ U)ᶜ Q ∧
      rk Q = 1 - α.area / E.area ∧ N ⊓ v.jets T E' (v.stack α.star u A ⊔ Q.pow ι) ≤ B := by
  obtain ⟨u', R', w', k', -, d', oU'⟩ := IsEnergyMinimisingPair.exists_label v.rich (T.countable.union r)
  have pos : 0 < α.area / E.area := div_pos (α.area_star ▸ c.pos) e.pos
  have one := (div_le_one e.pos).2 small
  have ratio := mul_div_cancel₀ α.area e.pos.ne'
  generalize α.area / E.area = ρ at *
  have ind V V' : Indep (u' V) (u V') := by sites [oU' V, oU V']
  let W := u'.prod u ind
  have kW : W.In v.const.toClass := k'.prod ind k v.const.closed
  have oW : W.In (On (R' ∪ R)) := Label.In.prod ind (fun V => On.inl (oU' V)) (fun V => On.inr (oU V)) (On.closed _)
  have tA : On T.sitesᶜ A := by sites
  have rA : On Rᶜ A := by sites
  have wA : On (R' ∪ R)ᶜ A := by sites
  have wN : On (R' ∪ R)ᶜ N := by sites
  have key {σ τ} := v.jets_shade_le (σ := σ) (τ := τ) m f g c e i ⟨a, tA⟩ n (by sites) l
  have oM : On (R' ∪ R)ᶜ (N ⊓ T.space.pow ι ⊓ (A ⊔ (T.K v.pt α).pow ι)) := by sites [T.on_space, T.on_K v.pt α]
  have fM : v.field (N ⊓ T.space.pow ι ⊓ (A ⊔ (T.K v.pt α).pow ι)) :=
    Class.inf _ (v.const_le (Class.inf _ n (Class.pow _ (v.const_space m)))) (Class.sup _ a (Class.pow _ (v.field_K m α)))
  generalize N ⊓ T.space.pow ι ⊓ _ = M at *
  have uni : (W.map (IsEnergyMinimisingPair.resampleBelow ρ)).IsUniform := by
    rw [Label.IsUniform, Label.law_map, Label.law_prod, w, w', IsEnergyMinimisingPair.map_resampleBelow pos one]
  have map {C : Class Ω} (h : W.In C) : (W.map (IsEnergyMinimisingPair.resampleBelow ρ)).In C := h.map
  refine ⟨_, u' (.Ioi ρ), v.isJets_stack e fM uni (map kW) ((map oW).off oM), k' _, by sites [oU' (.Ioi ρ)], ?_, ?_⟩
  · rw [u'.rk_eq measurableSet_Ioi, w', measureReal_restrict_apply measurableSet_Ioi, show Set.Ioi ρ ∩ .Ioc 0 1 = .Ioc ρ 1 by ext; simp; grind,
      Real.volume_real_Ioc_of_le one]
  have hM := (v.hasIntegral_stack e fM ((map oW).off oM)).of_map fun _ => oW.off (v.on_shade e fM oM _)
  have hB : W.HasIntegral (fun p => v.shade α.star p.2 A) (v.stack α.star u A) :=
    .of_map (f := Prod.snd) (m := measurable_snd) (A := (v.shade α.star · A)) (by rw [Label.prod_snd]; exact v.hasIntegral_stack c a (oU.off rA))
      fun _ => oW.off (v.on_shade c a wA _)
  have hQ : W.HasIntegral (fun p => if p.1 ∈ Set.Ioi ρ then ⊤ else ⊥) ((u' (.Ioi ρ)).pow ι) :=
    .of_map (f := Prod.fst) (m := measurable_fst) (A := fun t => if t ∈ Set.Ioi ρ then ⊤ else ⊥)
      (by rw [Label.prod_fst]; exact u'.hasIntegral_event measurableSet_Ioi) fun _ _ => by split_ifs <;> simp
  have h := (hB.sup hQ).congr (B := fun p => v.shade α.star (if ρ < p.1 then 1 else p.2) A) fun p => by
    by_cases h : ρ < p.1 <;> simp [h, v.shade_of_one_le c a le_rfl]
  refine (((Label.hasIntegral_on oW wN).inf (v.hasIntegral_jets m f h kW (fun V => by sites [oW V])
    fun _ => ⟨v.field_shade c a _, v.on_shade c a tA _⟩)).le_iff hM).2 ?_
  rw [Label.law_prod]
  filter_upwards [Measure.quasiMeasurePreserving_snd.ae w.ae_mem] with p t
  unfold IsEnergyMinimisingPair.resampleBelow
  split_ifs with h
  · exact key (by simp) (by nlinarith [e.pos])
  · exact key ⟨t.1.le, t.2.le⟩ (by rw [← mul_assoc, ratio])

end SteinbergRankThree.Surface.Var
