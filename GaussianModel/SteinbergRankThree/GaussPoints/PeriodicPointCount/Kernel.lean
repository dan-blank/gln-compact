import GaussianModel.SteinbergRankThree.Separation.Contacts.Main
import GaussianModel.SteinbergRankThree.Separation.Tubes.ValuedPoints
import GaussianModel.SteinbergRankThree.Surface.Variety.CongruenceLevels

noncomputable section
namespace SteinbergRankThree.Gauss.Count
open GaussianFoundations GaussianFoundations.Galois Maass Divisor Filter Topology RankTwoForms RankTwoForms.ValuedField Surface.Var Separation.Tubes
open scoped Pointwise

variable [Datum] {Z : Flow} {K : Lin} [Tensor K] [Complete K] {W : Weil Z} {σ : Action Z K} (𝓜 : Model W σ)

instance : (thin 𝔾).NeBot := (fun _ => inferInstance : ∀ G, (thin G).NeBot) 𝔾
instance (U : Level 𝔾) : U.thin.NeBot := U.thin_neBot
instance : 𝓜.v.cells.NeBot := 
  have h {G : HaarGroup} {P} [MulAction G P] {S : Surface 𝓜.Fn G P} (v : S.Var) : v.cells.NeBot := inferInstance; h 𝓜.v

def tr : Action 𝔾 𝓜.Fn where
  toFun g := 𝓜.act (translation W g)
  one_apply X := by rw [map_one]; exact 𝓜.act.one_apply X
  mul_apply g h X := by rw [map_mul]; exact 𝓜.act.mul_apply ..
  continuous X := (𝓜.act.continuous X).comp (Continuous.subtype_mk (continuous_const.prodMk continuous_subtype_val) _)

variable {𝓜} {X : 𝓜.Fn.Sub Unit} {ε : ℝ}

theorem tr_eq (g) (X : 𝓜.Fn.Sub Unit) : tr 𝓜 g X = 𝓜.v.act g X := act_translation ..

variable (R : 𝓜.S.Laws)

def contactElements : Set (𝓜.Fn.Sub Unit) := 𝓜.v.slim R.V (9 * R.C)

structure Kernel where
  T : Frame 𝓜.Fn 𝔾 𝓜.P
  ψ : Profile 𝔾
  mem : T ∈ 𝓜.v.frames
  fits : R.Fits T ψ
  ne_zero : ψ ≠ 0
  small : (tsupport ψ)⁻¹ * tsupport ψ ⊆ R.V

variable {R}

theorem mem_regular_of_mem_slim : X ∈ contactElements R → X ∈ 𝓜.v.regular := fun ⟨_, m, g, _, s, w, e⟩ => e ▸ regular_K_smul m (Surface.Laws.Fits.fits ⟨s, w⟩ m) g

namespace Kernel
variable (k : Kernel R)

def B : 𝓜.Fn.Sub Unit := k.T.K 𝓜.v.pt k.ψ

def a : ℝ := k.T.unit * k.ψ.area

def O : Set 𝔾 := (tsupport k.ψ)⁻¹ * tsupport k.ψ

theorem pos : 0 < k.a := mul_pos k.T.unit_pos (area_pos.2 k.ne_zero)

theorem compact : IsCompact k.O := (IsCompact.inv k.ψ.hasCompactSupport).mul k.ψ.hasCompactSupport

theorem gap {𝒳 : Set (𝓜.Fn.Sub Unit)} (compact : IsCompact 𝒳) (s : 𝒳 ⊆ contactElements R) (e : 0 < ε) : ∃ c > 0, ∀ᶠ t in atTop,
    ∀ (L : Lin) [Tensor L] [ValuedField L] (x y : 𝓜.Fn.Sub Unit → L.Sub Unit), 𝓜.v.IsPair t x y → ∀ θ > 0,
      excMod θ (x k.B) (y k.B) ≤ k.a / 2 → ∃ u ∈ k.O, ∀ X ∈ 𝒳, excMod (c * θ) (x (tr 𝓜 u X)) (y X) ≤ ε := by
  have r : 𝒳 ⊆ 𝓜.v.regular := fun _ i => mem_regular_of_mem_slim (s i)
  obtain ⟨N, sub, finite, cover⟩ := compact.finite_cover_balls (half_pos e)
  obtain ⟨c, pos, h⟩ := eventually_of_share k.mem k.fits (fun c f => ∃ u ∈ k.O, ∃ s ≥ c, ∀ X ∈ N, f s (𝓜.v.act u X) X ≤ ε / 2) fun p share _ l c f z h => by
    obtain ⟨u, i, touch⟩ := Pair.exists_touches k.mem k.fits k.ne_zero k.small share
    obtain ⟨s, a, q⟩ := ((finite.eventually_all.2 fun X j => (tendsto_excMod_zero (p.x (𝓜.v.act u X)) (p.y X)).eventually_lt_const
      ((excess_eq_zero₂.2 (touch.red_act_le le_rfl (s (sub j)))).trans_lt (half_pos e))).and self_mem_nhdsWithin).exists
    filter_upwards [z.eventually_le_const q, finite.eventually_all.2 fun X j =>
      (h s q _ (regular_act u (r (sub j))) _ (r (sub j))).eventually_le_const (a X j)] with t a b using ⟨u, i, s, a, b⟩
  refine ⟨c, pos, h.mono fun _ h L _ _ x y p θ q s => ?_⟩
  obtain ⟨u, i, s, l, h⟩ := h L x y p θ q s
  refine ⟨u, i, fun X a => ?_⟩
  obtain ⟨Y, b, d : exc X Y + exc Y X < ε / 2⟩ := Set.mem_iUnion₂.1 (cover a)
  rw [tr_eq]
  linarith [excMod_le_add (θ := c * θ) (x (𝓜.v.act u X)) (y X) (x (𝓜.v.act u Y)) (y Y), (p.left.act u).excess_value_le_of_regular (r a) (r (sub b)),
    p.right.excess_value_le_of_regular (r (sub b)) (r a), (excMod_mono _ _ (mul_le_mul_of_nonneg_right l q.le)).trans (h Y b)]

structure Diagonal (ε : ℝ) where
  T : Frame 𝓜.Fn 𝔾 𝓜.P
  α : Profile 𝔾
  mem : T ∈ 𝓜.v.frames
  fits : R.Fits T α
  ne_zero : α ≠ 0
  sites : Disjoint T.sites k.T.sites
  (D Y : 𝓜.Fn.Sub Unit)
  const : 𝓜.v.const D
  le_space : D ≤ T.space
  le : D ≤ T.K 𝓜.v.pt α ⊔ Y
  on : On k.T.sites Y
  close : dist Y k.B ≤ ε
  generates : ∀ᶠ t in atTop, ∀ (L : Lin) [Tensor L] [ValuedField L] (x : 𝓜.Fn.Sub Unit → L.Sub Unit), 𝓜.v.IsValue x → 𝓜.v.Keeps t x →
    T.unit * α.area * (rk Y - 2 * ε) ≤ exc (red (x D)) (red (x (T.K 𝓜.v.pt α)))

end Kernel

end SteinbergRankThree.Gauss.Count
