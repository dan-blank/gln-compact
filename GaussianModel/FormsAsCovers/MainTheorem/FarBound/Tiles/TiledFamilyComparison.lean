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

theorem lift_mem {S : Subring F} (h : ∀ g, f g ∈ S) (e) : FreeRing.lift f e ∈ S := by induction e using FreeRing.induction_on <;> simp [add_mem, mul_mem, *]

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

namespace Tiled

variable {ι : Type} [Fintype ι] {Z Z' : ι → B.Sub} (h : B.Tiled A δ k T n u Z Z')

abbrev pair (i : ι) := (h.lat i).1.pair eq t (h.lat i).2.1

variable (f) in
abbrev ops : Ops G B.values := .pi fun i => (h.pair eq t i).ops (B.φ <| f ·)

end Tiled

variable [Serves K F] [Algebra ℚ F]

end Box

end FormsAsCovers.Summit.Far.Tiles
