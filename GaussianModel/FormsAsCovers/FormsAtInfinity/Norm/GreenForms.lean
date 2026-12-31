import GaussianModel.FormsAsCovers.FormsAtInfinity.Norm.FormsComputeNorms
import GaussianModel.FormsAsCovers.FormsAtInfinity.Norm.CompactSupportGreenForm
import GaussianModel.FormsAsCovers.FormsAtInfinity.Norm.SeriesExactTest
import GaussianModel.FormsAsCovers.FormsAtInfinity.Norm.CompactSupportLimits

noncomputable section

namespace FormsAsCovers.Infinity.Norm

open Tests Filter Topology Setup
open MvPolynomial (X)
open scoped ContDiff

variable {P : Type} {Y : Space P} {n m : ℕ} {x : Point n} {v w : Point n → ExteriorFockSpace (Idx n)}

structure Term (F : Setup Y) (m : ℕ) where
  f : F.coords
  u : Fin m → F.Tame

variable {F : Setup Y} {Z : P → ℝ} {U : Ultrafilter P}

def poly (g : F.coords) (G : List (Term F m)) : Poly P := (G.map fun a => X (F.z * (g * a.f).1) * ∏ i, X (a.u i).1).sum

theorem poly_mem (g : F.coords) (G : List (Term F m)) : poly g G ∈ F.polys :=
  list_sum_mem (List.forall_mem_map.2 fun a _ => mul_mem (X_mem (g * a.f).2.one) (prod_mem fun i _ => X_mem (a.u i).2))

theorem cls_poly (l) (g : F.coords) (G : List (Term F m)) :
    F.cls l (poly g G) = (G.map fun a => F.co l (g * a.f) * F.cls l (∏ i, X (a.u i).1)).sum := by
  simp only [poly, map_list_sum, List.map_map, Function.comp_def, map_mul (F.cls l), co_apply]

namespace Atlas

variable (A : Atlas n F.toFibre)

def Reads (x : Point n) (u : P → ℝ) (h : Fn n) : Prop :=
  ∀ ε > 0, (F.Over A.At x ε fun p y => u p - F.z p * h.1 y) ∧ F.Over A.At x ε fun p y => -(u p - F.z p * h.1 y)

inductive Presents (x : Point n) : List (Term F m) → (Point n → ExteriorFockSpace (Idx n)) → Prop
  | zero {G} : (∀ a ∈ G, ∀ᶠ y in 𝓝 x, ∀ p, A.At p y → a.f.1 p = 0) → Presents x G 0
  | term {a : Term F m} (c : ℂ) (h k) : (∀ᶠ y in 𝓝 x, ∀ p, A.At p y → a.f.1 p = c.re * h.1 y) → (∀ i, A.Reads x (a.u i) (k i)) →
    Presents x [a] (c • monomial h k)
  | add {G G' v w} : Presents x G v → Presents x G' w → Presents x (G ++ G') (v + w)
  | congr {G v w} : Presents x G v → v =ᶠ[𝓝 x] w → Presents x G w

def Converges (l : Filter P) (x : Point n) : Prop := ∀ N ∈ 𝓝 x, ∀ᶠ p in l, ∃ y ∈ N, A.At p y

def Escapes (Z : P → ℝ) (U : Ultrafilter P) : Prop := (∀ᶠ p in U, 0 < Z p) ∧ ∀ x ∈ A.Ω, ¬A.Converges U x

def TendsToConstantAtEscape (Z : P → ℝ) (f : F.coords) : Prop := ∀ U, A.Escapes Z U →
  ∃ t, Tendsto f.1 U (𝓝 t) ∧ F.Flat (F.near Z U) (F.z * (f - t • 1).1) ∧ F.Flat (F.near Z U) (F.z * (f - t • 1).1 ^ 2)

def Vanishes (f : F.coords) : Prop := ∀ U, A.Escapes F.z U → f.1 =ᶠ[F.near F.z U] 0

variable {A}

theorem Escapes.mono {W} (h : A.Escapes W U) (le : W ≤ Z) : A.Escapes Z U := ⟨h.1.mono fun p m => m.trans_le (le p), h.2⟩

theorem Converges.mem_points (h : A.Converges U x) (m : x ∈ A.Ω) (u : ∀ᶠ p in U, 0 < Z p) : x ∈ A.points Z :=
  ⟨m, mem_closure_iff_nhds.2 fun N k => let ⟨p, z, y, a, b⟩ := (u.and (h N k)).exists; ⟨y, a, p, z, b⟩⟩

theorem Good.exists_coord {h} (g : A.Good h) : ∃ f, A.Vanishes f ∧ ∀ p x, A.At p x → f.1 p = h.1 x := by
  obtain ⟨f, c, e, s⟩ := A.coord h g.1 g.2
  obtain ⟨β, b, one⟩ := g.exists_one
  obtain ⟨f', c', e', s'⟩ := A.coord β b.1 b.2
  obtain ⟨K, sub, cpt, k⟩ := b.2
  refine ⟨⟨f, c⟩, fun U u => ?_, e⟩
  have z : ∀ᶠ p in U, 0 = f' p := by
    by_contra no
    obtain ⟨pt, m⟩ := ((u.1.and (U.eventually_not.2 no)).mono (q := fun p => ∃ y ∈ K, A.At p y) fun p m =>
      let ⟨x, a⟩ := s' p m.1 (Ne.symm m.2); (k x (e' p x a ▸ Ne.symm m.2)).imp fun _ => .imp_right (A.same a)).choice
    obtain ⟨x, i, lim⟩ := cpt.ultrafilter_le_nhds' (U.map pt) (m.mono fun _ => And.left)
    exact u.2 x (sub i) fun N h => (m.and (lim h)).mono fun p m => ⟨pt p, m.2, m.1.2⟩
  filter_upwards [F.near_pos, (tendsto_near (Z := F.z) (tame_div c'.one) (tendsto_const_nhds.congr' z)).eventually_ne zero_ne_one] with p z ne
  by_contra no
  obtain ⟨x, a⟩ := s p z.1 no
  exact ne ((e' p x a).trans (one x (e p x a ▸ no)))

theorem over_zero {ε} {u : P → Point n → ℝ} (e : 0 ≤ ε) (h : ∀ p y, A.At p y → u p y = 0) : F.Over A.At x ε u :=
  ⟨_, univ_mem, {F.z}, by simp, fun _ m => Finset.mem_singleton.1 m ▸ ⟨F.dom.div, _, Y.Convex.smul_mem e F.convex, fun p y _ a _ => by simp [h p y a]⟩⟩

theorem Piece.exists_green (h : A.Piece m w) : ∃ G : List (Term F m), (∀ a ∈ G, A.Vanishes a.f) ∧ ∀ x, A.Presents x G w := by
  replace h := h.mem_greens
  induction h using Submodule.closure_induction with
  | zero => exact ⟨[], nofun, fun _ => .zero nofun⟩
  | add _ _ _ _ p q =>
    obtain ⟨⟨G, a, b⟩, G', c, d⟩ := And.intro p q
    exact ⟨_, List.forall_mem_append.2 ⟨a, c⟩, fun x => (b x).add (d x)⟩
  | smul_mem c _ s =>
    obtain ⟨h, k, p, q, rfl⟩ := s
    obtain ⟨f, z, e⟩ := p.exists_coord
    choose u _ r using fun i => (q i).exists_coord
    refine ⟨[⟨c.re • f, fun i => ⟨_, (u i).2.one⟩⟩], List.forall_mem_singleton.2 fun U u => (z U u).mono fun p e => by simp [e],
      fun x => .term c h k (.of_forall fun y p a => by simp [e p y a]) fun i ε pos => ?_⟩
    constructor <;> exact over_zero pos.le fun p y a => by simp [r i p y a]

theorem Converges.exists_chart (h : A.Converges U x) (m : x ∈ A.Ω) (Z) :
    ∃ pt : P → Point n, ∀ h : Fn n, ∀ N ∈ 𝓝 x, ∀ᶠ p in F.near Z U, ∃ y ∈ N, A.At p y ∧ h.1 (pt p) = h.1 y := by
  have near : A.Converges (F.near Z U) x := fun N k => by
    obtain ⟨O, o, r⟩ := A.extend m k
    obtain ⟨β, g, one, supp⟩ := r 1
    obtain ⟨f, c, e, s⟩ := A.coord β g.1 g.2
    filter_upwards [F.near_pos, (tendsto_near (Z := Z) (tame_div c.one) (tendsto_const_nhds.congr'
      ((h O o).mono fun p ⟨y, m, a⟩ => ((e p y a).trans (one m)).symm))).eventually_ne one_ne_zero] with p z ne
    obtain ⟨y, a⟩ := s p z.1 ne
    exact (supp y (e p y a ▸ ne)).imp fun _ => .imp_right (A.same a)
  obtain ⟨O, o, r⟩ := A.extend m univ_mem
  obtain ⟨pt, k⟩ := Filter.skolem.1 (near O o)
  refine ⟨pt, fun h N n => ?_⟩
  obtain ⟨β, g, eq, -⟩ := r h
  obtain ⟨f, -, e, -⟩ := A.coord β g.1 g.2
  filter_upwards [k, near _ (inter_mem n o)] with p k ⟨y, m, a⟩
  exact ⟨y, m.1, a, by rw [← eq k.1, ← eq m.2, ← e p _ a, ← e p _ k.2]⟩

theorem TendsToConstantAtEscape.co_mul {f W} (h : A.TendsToConstantAtEscape Z f) (le : W ≤ Z) (u : A.Escapes W U) (g : F.coords) :
    ∃ t, Tendsto f.1 U (𝓝 t) ∧ F.co (F.near W U) (g * f) = t • F.co (F.near W U) g := by
  obtain ⟨t, lim, p, q⟩ := h U (u.mono le)
  obtain ⟨s, lim'⟩ := exists_tendsto (Z := W) g.2 U
  have k := near_mono (F := F) le U
  have z {f : F.coords} {t} (h : Tendsto f.1 (F.near W U) (𝓝 t)) : Tendsto (f - t • 1).1 (F.near W U) (𝓝 0) :=
    (tendsto_sub_nhds_zero_iff.2 h).congr (by simp)
  have a := Setup.co_mul (z (tendsto_near (tame_div f.2.one) lim)) (z lim') (q.2.mono k)
  have b : F.co (F.near W U) (f - t • 1) = 0 := Flat.cls ⟨p.1.mono k, p.2.mono k⟩ (f - t • 1).2.one
  refine ⟨t, lim, ?_⟩
  rw [show g * f = (g - s • 1) * (f - t • 1) + s • (f - t • 1) + t • g by ext; simp; ring]
  simp only [map_add, map_smul, a, b, smul_zero, zero_add]

end Atlas

end FormsAsCovers.Infinity.Norm
