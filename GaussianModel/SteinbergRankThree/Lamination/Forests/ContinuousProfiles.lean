import GaussianModel.SteinbergRankThree.Lamination.Forests.Main
import GaussianModel.SteinbergRankThree.Lamination.Diagonals.Frame

noncomputable section

namespace SteinbergRankThree.Lam

open GaussianFoundations Maass RankTwoForms Half Finset Function Filter Topology

variable [Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {V κ : Type} [Fintype V] [DecidableEq V] {ε : ℝ}

namespace Forest

variable (F : Forest V) (T : DisjointFramings K V)

def edge (v : V) (ψ : Profile 𝔾) : K.Sub Unit :=
  T.source.space ⊓ (F.up v).elim (fun u => (T u).frame.D (T v).frame ψ) fun x => (T v).frame.K (place x.1 x.2) ψ

theorem sub_ker_inr {v x} (e : F.up v = .inr x) (ψ : Profile 𝔾) : T.source.sub (F.ker T.label.toCuts v ψ) = F.edge T v ψ := by
  rw [ker_inr e ψ.continuous.measurable, T.sub_boxKer (by simp)]; simp [edge, e]

theorem sub_ker_le (v) (ψ : Profile 𝔾) : T.source.sub (F.ker T.label.toCuts v ψ) ≤ F.edge T v ψ := by
  rcases e : F.up v with u | x
  · rw [ker_inl e, edge, e]; exact T.sub_graphKer_le_D (ne_of_apply_ne _ (F.depth_lt e).ne) ψ
  · rw [F.sub_ker_inr T e]

theorem edge_le (p : 0 < ε) (v ψ) : F.edge T v ψ ≤ T.source.sub (F.ker T.label.toCuts v (ψ.lower ε)) := by
  rcases e : F.up v with u | x
  · rw [ker_inl e, edge, e]; exact T.D_le_sub_graphKer (ne_of_apply_ne _ (F.depth_lt e).ne) ψ p
  · rw [F.sub_ker_inr T e, edge, edge, e]; exact inf_le_inf_left _ (Frame.K_anti _ _ (ψ.lower_le_self ε))

theorem tendsto_edge (v) (ψ : Profile 𝔾) : Tendsto (fun ε => F.edge T v (ψ.lower ε)) (𝓝 0) (𝓝 (F.edge T v ψ)) :=
  tendsto_const_nhds.inf_nhds (by cases F.up v; exacts [Frame.tendsto_D_lower .., Frame.tendsto_K_lower ..])

variable [Nonempty V]

theorem sub_iInf (ψ : V → Gt → ℝ) : T.source.sub (⨅ v, F.ker T.label.toCuts v (ψ v)) = ⨅ v, T.source.sub (F.ker T.label.toCuts v (ψ v)) := by
  rw [T.source.sub_iInf (A := fun v => F.ker _ v _) fun _ => .iInf fun _ => .iInf fun _ => .iInf fun _ => .iInf fun _ => .iInf fun _ => .ker _]
  exact inf_eq_right.2 (iInf_le_of_le Classical.ofNonempty (T.source.sub_le _))

theorem iInf_edge_le (p : 0 < ε) (ψ : V → Profile 𝔾) : ⨅ v, F.edge T v (ψ v) ≤ T.source.sub (⨅ v, F.ker T.label.toCuts v ((ψ v).lower ε)) :=
  (iInf_mono fun v => F.edge_le T p v _).trans (F.sub_iInf T _).ge

theorem exists_locally (p : 0 < ε) (c : κ → V → Profile 𝔾) :
    ∃ N, ⨆ k, ⨅ v, F.edge T v (c k v) ≤ T.source.sub N ∧ ∀ s ∈ N, F.Locally T.label.toCuts (fun k v => (c k v).lower ε) s :=
  ⟨⨆ k, ⨅ v, F.ker T.label.toCuts v ((c k v).lower ε), iSup_le fun k => (F.iInf_edge_le T p _).trans (T.source.sub_mono (le_iSup_of_le k le_rfl)),
    fun _ m => .of_iSup m fun k _ m => .of_mem k (fun _ => (Divisor.continuous _).measurable) ((Submodule.mem_iInf _).1 m)⟩

variable {F T} {c : κ → V → Profile 𝔾}

omit [DecidableEq V] [Nonempty V] in
theorem Fits.lower (h : F.Fits T (c · ·)) (ε) : F.Fits T fun k v => (c k v).lower ε := h.imp fun _ h v => (h v).imp_left fun ⟨U, m, p, o, a, b, l, r⟩ =>
  ⟨U, m, p, o, a, b, fun k u => ((c k v).lower_le_self ε u).trans (l k u), fun k δ g p => (r k δ g (p.trans_le ((c k v).lower_le_self ε _))).imp
    fun _ h => ⟨h.1, h.2.1, max_le_max (sub_le_sub_right h.2.2 _) le_rfl⟩⟩

theorem Fits.le_iSup [Fintype κ] [Nonempty κ] (h : F.Fits T (c · ·)) {Y}
    (l : ∀ ε > 0, ∃ N, Y ≤ T.source.sub N ∧ ∀ s ∈ N, F.Locally T.label.toCuts (fun k v => (c k v).lower ε) s) : Y ≤ ⨆ k, ⨅ v, F.edge T v (c k v) := by
  have t : Tendsto (fun ε => ⨆ k, ⨅ v, F.edge T v ((c k v).lower ε)) (𝓝[>] 0) (𝓝 (⨆ k, ⨅ v, F.edge T v (c k v))) := by
    simp only [← sup_univ_eq_iSup, ← inf_univ_eq_iInf]
    exact .finset_sup_nhds_apply fun _ _ => .finset_inf_nhds_apply fun _ _ => (F.tendsto_edge ..).mono_left nhdsWithin_le_nhds
  refine le_sup_left.trans (eq_of_le_of_rk_le le_sup_right (ge_of_tendsto ((continuous_rk.tendsto _).comp t) (eventually_nhdsWithin_of_forall fun ε p => ?_))).ge
  have o := half_pos (α := ℝ) p
  obtain ⟨A, a, x⟩ := l _ o
  obtain ⟨B, b, y⟩ := F.exists_locally T o c
  have := (h.lower (ε / 2)).dim_le (fun _ _ => (Divisor.continuous _).measurable) o (inf_le_left (b := A ⊔ B)) fun s m =>
    .of_iSup ((sup_eq_iSup A B).le m.2) (Bool.rec y x)
  grw [sup_le (a.trans (T.source.sub_mono le_sup_left)) (b.trans (T.source.sub_mono le_sup_right)), T.source.rk_sub]
  refine ENNReal.toReal_le_of_le_ofReal (rk_nonneg _) (this.trans ?_)
  refine (dim_mono (le_inf (iSup_le fun _ => inf_le_left) le_rfl)).trans ?_
  rw [← T.source.ofReal_rk_sub, T.source.sub_iSup fun _ => inf_le_left]
  simp only [T.source.sub_sections_inf, sub_iInf, comp_apply]
  gcongr with k v
  exact (T.source.sub_mono (ker_anti fun u => by simp only [Divisor.lower_apply]; grind)).trans (F.sub_ker_le ..)

@[simps] def star (o : V) (x : G × Hs) : Forest V where
  up v := if v = o then .inr x else .inl o
  depth v := if v = o then 0 else 1
  depth_lt := by grind

end Forest

end SteinbergRankThree.Lam
