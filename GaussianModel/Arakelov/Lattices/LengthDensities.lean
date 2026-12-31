import GaussianModel.Arakelov.Lattices.SheafRing
import GaussianModel.Foundations.Places.Basic

noncomputable section
namespace Arakelov.Lattice
open GaussianVarieties Setting Ground GaussianFoundations GaussianFoundations.Sheaf GaussianFoundations.Places Function Filter Topology MeasureTheory
open scoped ENNReal
variable [Ground] {ι κ M M' : Type} [Finite ι] [Finite κ] [AddCommGroup M] [Module Arrows M] [AddCommGroup M'] [Module Arrows M']
  {F G X : L.Sheaf ι} {N P : Submodule Arrows M} {x y : M} {S T : Set L.Place} {v : L.Place} {f g : L.Place → ℝ≥0∞} {h k ε : ℝ≥0∞}

instance instNeBotPlaceLMinFilterNhdsAeMeasureVolume : (𝓝 v ⊓ ae volume).NeBot := inf_neBot_iff.2 fun _ s _ t => Set.inter_comm .. ▸ (Measure.dense_of_ae t).inter_nhds_nonempty s

def approach (v : L.Place) : Ultrafilter L.Place := .of (𝓝 v ⊓ ae volume)

def germ (v : L.Place) (f : L.Place → ℝ≥0∞) : ℝ≥0∞ := ((approach v).map f).lim

theorem tendsto_germ (v f) : Tendsto f (approach v) (𝓝 (germ v f)) := ((approach v).map f).le_nhds_lim
theorem germ_eq (t : Tendsto f (approach v) (𝓝 h)) : germ v f = h := tendsto_nhds_unique (tendsto_germ v f) t
@[simp] theorem germ_const : germ v (fun _ => h) = h := germ_eq tendsto_const_nhds
def loc (F G : L.Sheaf ι) (v : L.Place) : ℝ≥0∞ := .ofReal (locLen G v - locLen F v)

@[fun_prop] theorem measurable_loc : Measurable (loc F G) :=
  have m (F : L.Sheaf ι) : Measurable (locLen F) := (((measurable_tail F).sub_const _).stronglyMeasurable.integral_prod_right').measurable
  ((m G).sub (m F)).ennreal_ofReal

theorem ae_loc (l : G ≤ F) (s : sat F ≤ sat G) : ∀ᵐ v, locLen F v ≤ locLen G v ∧ loc F G v = ∫⁻ a in .Ioi 0, .ofReal (tail G v a - tail F v a) := by
  filter_upwards [ae_integrableOn_tail F, ae_integrableOn_tail G] with v a b
  have c : sheafCorank G = sheafCorank F := by rw [sheafCorank, sheafCorank, s.antisymm (sat.mono l)]
  have e : locLen G v - locLen F v = ∫ a in .Ioi 0, tail G v a - tail F v a := (integral_sub b a).symm.trans (by simp [c])
  have p (a) := sub_nonneg.2 (tail_anti l v a)
  exact ⟨sub_nonneg.1 (e ▸ integral_nonneg p), by rw [loc, e, ofReal_integral_eq_lintegral_ofReal (by simpa [c, Pi.sub_def] using! b.sub a) (.of_forall p)]⟩

namespace AdditiveSheafSize

open Classical in
def ofLocal (Φ : (L.Place → ℝ≥0∞) → ℝ≥0∞) (h : ℝ≥0∞) (zero : Φ 0 = 0) (add : ∀ {f g k}, Measurable f → (∀ᵐ v, f v + g v = k v) → Φ f + Φ g = Φ k) : AdditiveSheafSize where
  of F G := if sat F ≤ sat G then Φ (loc F (F ⊓ G)) + h * .ofReal (hid (F ⊓ G) - hid F) else ∞
  self F := by unfold loc; simpa
  self_inf F G := by simp
  add_of_le {_ _ F G H} l k := by
    simp only [inf_eq_right.2, l, k, k.trans l]
    by_cases s : sat F ≤ sat H
    swap; grind [top_add, add_top]
    have a := s.trans (sat.mono k); have b := (sat.mono l).trans s
    simp only [s, a, b, ite_true]
    rw [add_add_add_comm, ← mul_add, ← ENNReal.ofReal_add (sub_nonneg.2 (hiddenLength_anti l a)) (sub_nonneg.2 (hiddenLength_anti k b)), sub_add_sub_cancel', add measurable_loc]
    filter_upwards [ae_loc l a, ae_loc k b] with v p q
    exact (ENNReal.ofReal_add (sub_nonneg.2 p.1) (sub_nonneg.2 q.1)).symm.trans (by simp [loc])
  map_left f F G := by
    have i : sat (F.map f) ≤ sat G ↔ sat F ≤ sat (G.comap f) := by simp [Lin.Sub.map_le_iff]
    refine if_ctx_congr i (fun s => ?_) fun _ => rfl
    have k : F ⊓ G.comap f ⊓ .ker f = F ⊓ .ker f := by ext; simp +contextual
    have e := locLen_exact f (inf_le_left (a := F) (b := G.comap f)) (by simpa using s)
    have a := height_exact f (F ⊓ G.comap f)
    simp only [k, Lin.Sub.map_inf_comap, sub_self, zero_add] at e a
    have b := integral_congr_ae e
    rw [integral_sub (integrable_locLen _) (integrable_locLen _), integral_sub (integrable_locLen _) (integrable_locLen _)] at b
    rw [← add (f := loc F (F ⊓ G.comap f)) (g := 0) measurable_loc (e.mono fun _ e => by simp [loc, e]), zero, add_zero]
    congr 3; simp only [hid]; linarith [height_exact f F]

def region (S : Set L.Place) (h : ℝ≥0∞) : AdditiveSheafSize :=
  ofLocal (∫⁻ v in S, · v) h (by simp) fun m e => (lintegral_add_left m _).symm.trans (lintegral_congr_ae (ae_restrict_of_ae e))

abbrev total : AdditiveSheafSize := region .univ 1

variable {μ μ' ν : AdditiveSheafSize}

def Adds (μ μ' ν : AdditiveSheafSize) : Prop := ∀ {ι : Type} [Finite ι] (F G : L.Sheaf ι), ν.of F G = μ.of F G + μ'.of F G

def image (μ : AdditiveSheafSize) (P : Submodule Arrows M) (X : L.Sheaf ι) (x : M) : ℝ≥0∞ := ⨅ (G) (_ : Colon P X x G), μ.of X G

theorem image_le (c : Colon P X x G) : μ.image P X x ≤ μ.of X G := iInf₂_le G c
theorem Adds.image (a : Adds μ μ' ν) : ν.image P X x = μ.image P X x + μ'.image P X x :=
  le_antisymm (ENNReal.le_iInf₂_add_iInf₂ fun _ c _ d => (image_le (c.sup d)).trans ((a X _).trans_le (add_le_add (μ.anti le_sup_left) (μ'.anti le_sup_right))))
    (le_iInf₂ fun _ c => (add_le_add (image_le c) (image_le c)).trans (a X _).ge)

end AdditiveSheafSize

open AdditiveSheafSize

end Arakelov.Lattice
