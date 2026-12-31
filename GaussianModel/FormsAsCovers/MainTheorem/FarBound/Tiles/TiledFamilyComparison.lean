import GaussianModel.FormsAsCovers.MainTheorem.FarBound.Tiles.BoxSpans
import GaussianModel.FormsAsCovers.MainTheorem.FarBound.Tiles.ModulesNearPencil

noncomputable section

namespace FormsAsCovers.Summit.Far.Tiles

open FormsAsCovers.Bound.Flat GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand.Variety Words Space
open Filter (atTop)
open scoped ENNReal Pointwise

variable {K F G : Type} [OpField K] [OpField F] [Consts K F] {A : Set F} {𝔹 : Band K F} {k n T : ℕ} {δ u d : ℝ} {a : F} {f : G → F} {V : Values}

set_option maxHeartbeats 800000

def Band.span (𝔹 : Band K F) (A : Set F) : AddSubgroup F := .closure (A * 𝔹.ring)

def Band.actingElements (𝔹 : Band K F) (A : Set F) : Subring F where
  carrier := {x | ∀ a ∈ 𝔹.span A, x * a ∈ 𝔹.span A}
  zero_mem' := by simp
  one_mem' := by simp
  neg_mem' := by simp
  add_mem' p q a m := add_mul _ _ a ▸ add_mem (p a m) (q a m)
  mul_mem' p q a m := mul_assoc _ _ a ▸ p _ (q a m)

theorem lift_mem {S : Subring F} (h : ∀ g, f g ∈ S) (e) : FreeRing.lift f e ∈ S := by induction e using FreeRing.induction_on <;> simp [add_mem, mul_mem, *]

theorem Space.mem_word {𝔸 : Space F} {Z v} (h : 𝔸.mul 𝔹.ring Z ≤ Z) (m : a ∈ 𝔹.span A) (k : v ∈ Z) : 𝔸.φ a v ∈ 𝔸.mul A Z := by
  induction m using AddSubgroup.closure_induction with
  | mem _ m => obtain ⟨a, p, b, q, rfl⟩ := m; simpa using mem_times (φ := 𝔸.φ) p (h (mem_times q k))
  | _ => simp_all [add_mem]

theorem Space.keeps_word {𝔸 : Space F} {Z} (h : 𝔸.mul 𝔹.ring Z ≤ Z) (m : a ∈ 𝔹.actingElements A) : 𝔸.mul A Z ≤ (𝔸.mul A Z).comap (𝔸.φ a) :=
  times_le.2 fun b p v k => by simpa using mem_word h (m b (AddSubgroup.subset_closure ⟨b, p, 1, 𝔹.ring.one_mem, mul_one b⟩)) k

variable (𝔹 A f k T n u d) in
structure Target (W : Ops G V) where
  {Z : Type}
  ev : F → Z → W.M
  add {a b : F} : a ∈ 𝔹.span A → b ∈ 𝔹.span A → ev (a + b) = ev a + ev b
  act (e : FreeRing G) (z : Z) {a : F} : a ∈ 𝔹.span A → W.act e (ev a z) = ev (FreeRing.lift f e * a) z
  kill {a : F} : a ∈ 𝔹.span A → ev (𝔹.y ^ k * a) = 0
  const (c : K) (z : Z) : ∃ z', ∀ a, ev (a * emb K F c) z = ev a z'
  hall {c : F} {κ : ℝ} {Φ : Submodule V.R W.M} : c ∈ 𝔹.ring → 0 ≤ κ → 𝔹.CokernelLengthLECost T n c κ → (∀ z, ev c z ∈ Φ) → W.space.len ≤ W.space.dim Φ + (κ + d) * u

abbrev Space.values (𝔸 : Space F) [Algebra ℚ 𝔸.R] [RamanujanBound.BigLength 𝔸.R] : Values := ⟨𝔸.R⟩

instance (𝔸 : Space F) [Algebra ℚ 𝔸.R] [RamanujanBound.BigLength 𝔸.R] (W : Mod ℤ 𝔸.values) : Module 𝔸.R W.M := W.module

namespace Target

variable {W : Ops G V}

def scaled (X : Target A 𝔹 k n T u d f W) {r : ℝ} (p : 0 ≤ r) : Target A 𝔹 k n T (r * u) d f (scaled W r) := ⟨X.ev, X.add, X.act, X.kill, X.const, fun {_ _ Φ} a b c e => by
  rw [(like_scaled W p).len, show (Tiles.scaled W r).space.dim Φ = r * W.space.dim Φ from ENNReal.toReal_ofReal_mul _ _ p]
  linarith [mul_le_mul_of_nonneg_left (X.hall (Φ := Φ) a b c e) p]⟩

variable [Serves K F] [Algebra ℚ F] {E : Free 𝔹.toGrid} [Algebra ℚ E.R] [RamanujanBound.BigLength E.R] (X : Target A 𝔹 k (n + 1) T (n * E.u) d f W) (eq : length E.values = E.G) {𝓜}
  (h : E.HasModels 𝓜) (pos : 0 < n) {P Q : Pair E.N E.values}

def val (P : Pair E.N E.values) (σ : E.N → F) (x : P.space.M) : X.Z → W.M := X.ev (σ (P.cls_surjective x).choose)

include h

include eq pos

end Target

section

variable {N : Type} [AddCommGroup N] [Module V.R N] (P : Pair N V) {v w : N}

open Classical in
def clsOf (v : N) : P.space.M := if h : v ∈ P.hi then P.cls ⟨v, h⟩ else 0

variable {P}

theorem clsOf_eq (h : v ∈ P.hi) : clsOf P v = P.cls ⟨v, h⟩ := by simp [clsOf, h]

theorem clsOf_add (p : v ∈ P.hi) (q : w ∈ P.hi) : clsOf P (v + w) = clsOf P v + clsOf P w := by rw [clsOf_eq p, clsOf_eq q, clsOf_eq (add_mem p q), ← map_add]; rfl

theorem act_clsOf {φ : F →+* Module.End V.R N} (h : ∀ g, φ (f g) ∈ P.ring) (e) (m : v ∈ P.hi) : (P.ops (φ <| f ·)).act e (clsOf P v) = clsOf P (φ (FreeRing.lift f e) v) := by
  have mem : ∀ e, φ (FreeRing.lift f e) ∈ P.ring := lift_mem (S := P.ring.comap φ) h
  have : (P.ops (φ <| f ·)).act e = P.act (φ (FreeRing.lift f e)) := by
    induction e using FreeRing.induction_on with
    | neg_one => simpa [neg_eq_iff_add_eq_zero] using (Pair.act_add P.ring.one_mem (neg_mem P.ring.one_mem)).symm
    | _ => simp [Pair.act_add (mem _) (mem _), Pair.act_mul (mem _) (mem _), *]
  rw [this, clsOf_eq m, Pair.act_cls (mem e), ← clsOf_eq]

end

namespace Box

variable {B : Box 𝔹} [Algebra ℚ B.R] [RamanujanBound.BigLength B.R] (eq : length B.values = B.G) (t : 𝔹.IsTame A)

def Lat.pair {Z Z'} (p : B.Lat Z) (q : B.Lat Z') : Pair B.N B.values :=
  ⟨B.G.closure (B.mul A Z), B.G.closure (B.mul A Z'), show length B.values _ _ ≠ ∞ by rw [eq, B.G.closure_left, B.G.closure_right]; exact p.word_ne q t⟩

theorem Lat.mem_ring {Z Z'} (p : B.Lat Z) (q : B.Lat Z') (m : a ∈ 𝔹.actingElements A) : B.φ a ∈ (p.pair eq t q).ring :=
  have key {Z} (p : B.Lat Z) := (B.G.closure_mono (keeps_word p.stable m)).trans (B.G.closure_comap ..).le; ⟨key p, key q⟩

theorem Lat.codim_le {Z Z' Y} (p : B.Lat Z) (q : B.Lat Z') (le : Z' ≤ Z) (l : Y ≤ Z) {Φ : Submodule B.values.R (p.pair eq t q).space.M} (m : ∀ v ∈ Y, clsOf _ v ∈ Φ) :
    length B.values ⊤ Φ ≤ B.G (B.mul A Z) (Z ⊔ B.mul A Z') + B.G Z (Y ⊔ Z') := by
  have lo := (B.G.le_closure _).trans ((p.pair eq t q).le_preimage (B.G.closure_mono (mul_mono le)) Φ)
  rw [show ⊤ = (p.pair eq t q).image (p.pair eq t q).hi from (eq_top_iff.2 fun x _ => (Pair.cls_surjective _ x).imp fun v e => ⟨v.2, e⟩).symm, Pair.length_image _ le_rfl]
  refine (show length B.values (p.pair eq t q).hi ((p.pair eq t q).preimage Φ) = B.G _ _ from congrArg (fun G : Gauge B.R => G (p.pair eq t q).hi ((p.pair eq t q).preimage Φ)) eq).trans_le
    ((B.G.closure_left ..).trans_le ((B.G.triangle ..).trans (add_le_add le_rfl ((gauge_sup_le lo).trans (B.G.anti_right (sup_le ?_ ((le_times t.1).trans lo)))))))
  exact fun v k => ⟨⟨v, B.G.le_closure _ (le_times t.1 (l k))⟩, (congrArg (· ∈ Φ) (clsOf_eq _)).mp (m v k), rfl⟩

namespace Tiled

variable {ι : Type} [Fintype ι] {Z Z' : ι → B.Sub} (h : B.Tiled A δ k T n u Z Z')

abbrev pair (i : ι) := (h.lat i).1.pair eq t (h.lat i).2.1

variable (f) in
abbrev ops : Ops G B.values := .pi fun i => (h.pair eq t i).ops (B.φ <| f ·)

def target (acts : ∀ g, f g ∈ 𝔹.actingElements A) (δ0 : 0 ≤ δ) : Target A 𝔹 k n T u (1 + δ * k) f (h.ops f eq t) :=
  have mem {a i} (m : a ∈ 𝔹.span A) (z : Z i) : B.φ a z ∈ (h.pair eq t i).hi := B.G.le_closure _ (Space.mem_word (h.lat i).1.stable m z.2)
  { Z := ∀ i, Z i
    ev a z i := clsOf _ (B.φ a (z i))
    add p q := funext₂ fun z i => by rw [map_add]; exact clsOf_add (mem p _) (mem q _)
    act e z a m := funext fun i => (Ops.IsHom.act (X := h.ops f eq t) (Y := (h.pair eq t i).ops (B.φ <| f ·)) (f := .proj i) (fun _ _ _ => rfl) ..).trans <|
      (act_clsOf (fun g => Lat.mem_ring eq t _ _ (acts g)) e (mem m (z i))).trans (congrArg _ (LinearMap.congr_fun (map_mul B.φ _ a) _).symm)
    kill {a} m := funext₂ fun z i => by
      have := Space.mem_word (h.lat i).2.1.stable m (h.depth i ⟨_, (z i).2, rfl⟩)
      rw [((𝔹.y_central a).pow_left k).eq, map_mul]
      exact (clsOf_eq (P := h.pair eq t i) (B.G.le_closure _ (mul_mono (h.lat i).2.2 this))).trans ((Pair.cls_eq_zero _).2 (B.G.le_closure _ this))
    const c z := ⟨fun i => ⟨_, (h.lat i).1.stable (mem_times (𝔹.sec_le (show 1 * emb K F c ∈ _ from (𝔹.sec 0 0).smul_mem (.op c) (𝔹.one ..))) (z i).2)⟩, by simp⟩
    hall {c κ Φ} m κ0 cost all := by
      classical
      have u0 := h.pos
      rw [← sub_le_iff_le_add', ← codim_eq']
      refine ENNReal.toReal_le_of_le_ofReal (by positivity) (((length _).anti_right (Y' := .pi .univ fun i => Φ.comap (.single B.values.R (fun i => (h.pair eq t i).space.M) i))
        (Submodule.iSup_map_single.ge.trans (iSup_le fun _ => Submodule.map_comap_le ..))).trans ?_)
      refine (((length _).mono_left (Submodule.pi_top .univ).ge).trans ((length _).pi ..).le).trans ((Finset.sum_le_sum fun i _ =>
        (h.lat i).1.codim_le eq t (h.lat i).2.1 (h.lat i).2.2 ((h.lat i).1.map_le m) ?_).trans ?_)
      · rintro _ ⟨v, k, rfl⟩
        have := all (Pi.single i ⟨v, k⟩)
        rwa [funext (Pi.apply_single (fun j (z : Z j) => clsOf (h.pair eq t j) (B.φ c z)) (fun j => (congrArg _ (map_zero _)).trans ((clsOf_eq (zero_mem _)).trans (map_zero _))) i ⟨v, k⟩)] at this
      refine (Finset.sum_add_distrib.trans_le (add_le_add h.fills (h.cones c m κ κ0 cost))).trans_eq ?_
      rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; ring_nf }

end Tiled

variable [Serves K F] [Algebra ℚ F]

end Box

end FormsAsCovers.Summit.Far.Tiles
