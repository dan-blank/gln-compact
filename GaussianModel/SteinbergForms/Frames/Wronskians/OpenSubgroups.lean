import GaussianModel.SteinbergForms.Frames.Defs
import GaussianModel.SteinbergForms.Frames.Shadows.Plateau
import GaussianModel.SteinbergForms.Variety.Stars.Multiplicities
import GaussianModel.SteinbergForms.Frames.RationalField
import GaussianModel.SteinbergForms.Model.Restriction.Variety

noncomputable section
namespace SteinbergForms
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology SteinbergForms.Stars MeasureTheory
variable {Ω Ω' : Lin} [Tensor Ω] [Complete Ω] [Tensor Ω'] [Complete Ω'] {G H : DimGroup} {P P' ι : Type} [MulAction G P] [MulAction G P'] [Fintype ι]
  {S : Variety Ω G P} {S' : Variety Ω' G P'} {v : S.Var} {v' : S'.Var} {κ c : ℝ} {U : ι → Frame Ω G P} {A : ι → Cell G}

namespace Variety.Var

def IsSharp (v : S.Var) (U : ι → Frame Ω G P) (A : ι → Cell G) (c : ℝ) : Prop := ∃ g : ι → _, letI L (a) := (U a).move (g a)
  (Pairwise fun a b => Disjoint (L a).sites (L b).sites) ∧ ∃ Y, v.const Y ∧ Y ≤ kernels L A v.pt ∧ exc (spaces L) Y ≤ c * exc (spaces L) (kernels L A v.pt)

structure Wronskians (v : S.Var) (κ : ℝ) : Prop where
  onto {s : ℝ} : 0 < s → ∃ V ∈ 𝓝 (1 : G), ∀ T ∈ v.frames, ∀ ψ : Cell G, ψ.supp ⊆ V → s • ψ.peak ≤ T.width → exc T.space (T.K v.pt ψ) = T.unit * ψ.area
  lower {h : ℝ} : 0 < h → h < κ → ∀ᶠ n : ℕ in atTop, ∀ {t : Width} {w : Option (Fin n) → Width}, t.Pos → (∀ a, (w a).Pos) → ∀ᶠ ψ in G.plateau t, ∀ᶠ α in G.thin,
    ∃ W ∈ v.frames, W.width = (n * (κ - h)) • t ∧ ∃ U : _ → _, (∀ a, U a ∈ v.frames ∧ (U a).width = w a) ∧
      Into v.const h (v.pad W α) (∏ a, v.pad (U a) (Option.elim' α (fun _ => ψ) a))
  upper {h : ℝ} : 0 < h → ∀ᶠ n : ℕ in atTop, ∀ {t : Width} {s s' : ℝ}, t.Pos → 0 < s → 0 < s' → ∀ᶠ ψ in G.plateau t, ∀ᶠ α : Cell G in G.thin,
    ∃ T ∈ v.frames, ∃ T' ∈ v.frames, T.width = s • t ∧ T'.width = s' • t ∧
      v.IsSharp (Option.elim' T' fun _ : Fin n => T) (Option.elim' α fun _ => ψ) (G.vol ((n * (s + κ + h) + s') • t) / α.area)

theorem IsSharp.hull_le [IsRich Ω] (h : v.IsSharp U A c) (p : 0 ≤ c) {Λ : ℝ} (l : 0 ≤ Λ) : (∏ a, v.pad (U a) (A a)).hull v.const Λ ≤ c := by
  obtain ⟨g, d, Y, y, k, b⟩ := h
  rw [v.prod_pad d, Sys.hull, ← Sys.raw, Sys.raw_sys_eq_unnormalisedHull, Sys.rank_sys]
  exact div_le_of_le_mul₀ (exc_nonneg ..) p ((rawHull_le l y).trans (by rwa [excess_eq_zero₂.2 k, mul_zero, add_zero]))

namespace Wronskians
variable (w : v.Wronskians κ) {t u : Width}
include w

theorem has [IsRich Ω] (c : v.Corrects) (z : 0 < κ) : v.HasWronskians κ where
  onto p q e := by
    obtain ⟨V, n, h⟩ := w.onto q
    filter_upwards [plateau_support n, plateau_peak p] with ψ s k T m l
    exact (mul_le_of_le_one_left (mul_nonneg T.unit_pos.le ψ.area_nonneg) (by linarith)).trans (h T m ψ s (k ▸ l)).ge
  lower {h} a b := by
    filter_upwards [w.lower a b, eventually_gt_atTop 0] with n H n0 t s p q
    have r : ((h * n / 2) • t).Pos := p.smul (by positivity)
    filter_upwards [H (w := Option.elim' _ fun _ => s • t) p (Option.rec r fun _ => p.smul q)] with ψ H
    filter_upwards [H, v.thin_fits_all r, v.thin_fits_all (p.smul (c := n * (κ - h)) (mul_pos (by positivity) (sub_pos.2 b)))]
      with α ⟨W, m, e, U, u, i⟩ f f' ε ε' X Y x k y
    refine ⟨(x.pow n).mul y.over, y.ne_zero, fun δ l => ⟨W, m, e, f' W m e, ?_⟩⟩
    have g := half_pos (sub_pos.2 l)
    obtain ⟨T, mem, wide, -, j⟩ := y.into _ (lt_add_of_pos_right _ g)
    rw [Fintype.prod_option, mul_comm] at i
    rw [← Fin.prod_const]
    refine (i.trans ((Into.prod fun a _ => k _ (u (some a)).1 (u _).2).mul ((c.widen (u none).1 mem (f _ (u _).1 (u _).2) y.ne_zero
      (fun j => ?_) _ g).trans j))).mono (by simp; linarith)
    rw [wide, (u _).2]; exact mul_lt_mul_of_pos_right (half_lt_self (by positivity)) (p j)
  upper a := (w.upper a).mono fun n H t s s' p q r => (H p q r).mono fun ψ H => H.mono fun α ⟨T, m, T', m', e, e', k⟩ => ⟨T, m, T', m', e.ge, e'.ge, fun Λ l => by
    simpa [mul_comm] using k.hull_le (div_nonneg (G.vol_pos (p.smul (by positivity))).le α.area_nonneg) l⟩

end Wronskians
end Variety.Var

namespace OpenHom
variable (f : OpenHom H G)

theorem tendsto_push_thin : Tendsto f.push H.thin G.thin := Cell.tendsto_thin
  (fun V n => by simpa using Cell.thin_support (f.isOpenEmbedding.continuous.tendsto' 1 1 (_root_.map_one _) n)) (by simpa using Cell.tendsto_peak_thin)
  (by simpa only [← Cell.peak_pos, peak_push] using Cell.thin_ne_zero)

theorem tendsto_push_plateau (t) : Tendsto f.push (H.plateau t) (G.plateau t) := by
  have o := f.isOpenEmbedding
  have key (φ : Profile H) : ∃ g : Profile G, (∀ u, g (f u) = φ u) ∧ ∀ u, g u ≠ 0 → u ∈ Set.range f := by
    have z (u) (n : u ∉ Set.range f) : Function.extend f φ 0 u = 0 := Function.extend_apply' _ _ _ n
    have e (u) : Function.extend f φ 0 (f u) = φ u := o.injective.extend_apply ..
    have s (u) (n : u ∉ f '' tsupport φ) : Function.extend f φ 0 u = 0 := (em _).elim (fun ⟨v, h⟩ => h ▸ (e v).trans
      (image_eq_zero_of_notMem_tsupport fun m => n ⟨v, m, h⟩)) (z u)
    refine ⟨.ofFun _ (fun u => (em _).elim (fun ⟨v, h⟩ => h ▸ (φ.nonneg v).trans (e v).ge) fun n => (z u n).ge) (continuous_iff_continuousAt.2 fun u => ?_)
      (.intro (φ.hasCompactSupport.image o.continuous) s), e, fun u => not_imp_comm.1 (z u)⟩
    obtain ⟨v, rfl⟩ | n := em (u ∈ Set.range f)
    · exact o.continuousAt_iff.1 (φ.continuous.congr fun u => (e u).symm).continuousAt
    · exact continuousAt_const.congr (mem_of_superset (f.isClosedEmbedding.isClosed_range.compl_mem_nhds n) fun u n => (z u n).symm)
  choose g e z using key
  have level (φ) (p : ℝ → Prop) (n : ¬p 0) : {u | p (g φ u)} = f '' {u | p (φ u)} := by
    simpa only [Set.preimage_ofPred_eq, e] using (Set.image_preimage_eq_of_subset (s := {u | p (g φ u)}) fun u h => z φ u fun k => n (k ▸ h)).symm
  have s (φ) : tsupport (g φ) = f '' tsupport φ := (congrArg _ (level φ (· ≠ 0) (by simp))).trans (f.isClosedEmbedding.closure_image_eq _)
  have vol (E) : volume.real (f '' E) = volume.real E := by rw [Measure.real, Measure.real, ← f.comap_volume, o.measurableEmbedding.comap_apply]
  refine tendsto_map'_iff.2 ((tendsto_map.comp (SteinbergRankThree.tendsto_plateau (ψ := g) (fun V n => ?_) (SteinbergRankThree.plateau_bounds.mono fun φ h u => ?_) ?_)).congr fun φ => ?_)
  · simpa [s] using SteinbergRankThree.plateau_support (o.continuous.tendsto' 1 1 (_root_.map_one _) n)
  · exact not_lt.1 fun l => let ⟨v, k, _⟩ := (level φ (1 < ·) (by simp)).le l; (h.2 v).not_gt k
  · simpa only [s, fun φ => level φ (· = 1) (by simp), vol] using SteinbergRankThree.tendsto_share_plateau
  simp only [Function.comp, push_scale]; congr 1; ext u a
  simp only [f.mem_push, Cell.mem_cube]
  exact ⟨fun h => (z φ u ((h.1 0).trans (h.2 0)).ne').imp fun v (k : f v = u) => ⟨by rwa [← e, k], k⟩, by rintro ⟨v, h, rfl⟩; rwa [e]⟩

theorem wronskians (n : S.nhd ⊆ f.range) (w : v.Wronskians κ) : (f.var n v).Wronskians κ where
  onto p := let ⟨V, m, h⟩ := w.onto p
    ⟨_, f.isOpenEmbedding.continuous.tendsto' 1 1 (_root_.map_one _) m, by
      rintro _ ⟨T, m, rfl⟩ ψ s l; exact f.area_push ψ ▸ h T m (f.push ψ) (by simpa) (by simpa using l)⟩
  lower a b := (w.lower a b).mono fun k H t u p q => ((f.tendsto_push_plateau t).eventually (H p q)).mono fun ψ H =>
    (f.tendsto_push_thin.eventually H).mono fun α ⟨W, m, e, U, u, i⟩ => ⟨_, ⟨W, m, rfl⟩, e, f.frame ∘ U, fun a => ⟨⟨_, (u a).1, rfl⟩, (u a).2⟩, by
      rw [Fintype.prod_option] at i ⊢; exact i⟩
  upper a := (w.upper a).mono fun k H t s s' p q r => ((f.tendsto_push_plateau t).eventually (H p q r)).mono fun ψ H =>
    (f.tendsto_push_thin.eventually H).mono fun α ⟨T, m, T', m', e, e', h⟩ => ⟨_, ⟨T, m, rfl⟩, _, ⟨T', m', rfl⟩, e, e', by
      have c {X Y : Type _} (g : X → Y) (x y) : (Option.elim' (g x) fun _ : Fin k => g y) = g ∘ Option.elim' x fun _ => y := funext (Option.rec rfl fun _ => rfl)
      rw [c f.push, area_push] at h; rw [c f.frame, f.vol_eq]; exact h⟩

end OpenHom
end SteinbergForms
