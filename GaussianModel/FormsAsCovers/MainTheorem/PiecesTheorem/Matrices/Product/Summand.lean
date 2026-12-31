import GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Matrices.Product.SheafCellProduct
import GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Matrices.Product.Poles
import GaussianModel.FormsAsCovers.MainTheorem.Model.WeakModule.UniformModulus

noncomputable section

namespace FormsAsCovers.Summit.Prime
open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Filter Topology Model Model.Over Matrix Finset
open GaussianFoundations.TestsBoundedBy (even odd spare)
open Weak (ample isConvex_of_ample)

local notation "I" => ℕ × ℕ × ℕ

local infixl:70 " ⬝ " => @HMul.hMul _ _ _ Matrix.instHMulOfFintypeOfMulOfAddCommMonoid

section
open FormsAsCovers.Tuples
variable {L : Lin} [Tensor L] [Complete L] [Products L]

def homology (d : Op L) (A B : L.Sub Unit) : ℝ := exc (B ⊓ pre d A) (A ⊔ Tuples.img d B)

theorem homology_eq {d : Op L} {A B : L.Sub Unit} (sq : d * d = 0) (le : A ≤ B) (a : Tuples.img d A ≤ A) (b : Tuples.img d B ≤ B) : homology d A B = Labels.irregularity d A B := by
  have z : Tuples.img d (Tuples.img d B) ≤ A := by rw [← Tuples.img_mul, sq]; simp
  rw [homology, excess_of_ge₂ (sup_le (le_inf le (Tuples.img_le_iff.1 a)) (le_inf b (Tuples.img_le_iff.1 z))), Labels.irregularity]
  have x : exc (Tuples.img d B) A = exc B (pre d A) := Stable.exc_img_eq_exc_pre ..
  linarith [excess_eq_rank_sub_rank_inf₂ B (pre d A), show exc (Tuples.img d B) A = rk (A ⊔ Tuples.img d B) - rk A by rw [sup_comm]; rfl]

theorem exists_homology (d e f : Op L) : ∃ r : Op L, ‖r‖ ≤ homology d e.range f.range ∧
    ∀ (φ : Op L →+* Op L) x, φ e ∣ φ (d * f) * x → ∃ u v, φ f * x = φ e * u + φ (d * f) * v + φ r * x := by
  have reg (x : Op L) : ∃ y, x * y * x = x := let ⟨y, k, _⟩ := Mx.regular (.of fun _ _ : Unit => x); ⟨y () (), by simpa [mul_apply] using congrFun₂ k () ()⟩
  have sub (x y : Op L) : (x * y).range ≤ x.range := img_range.ge.trans img_le_range
  have ker {x y : Op L} (z : x * y = 0) : y.range ≤ x.ker := excess_eq_zero₂.1 (by rw [← Tuples.rk_img, img_range, z]; simp)
  obtain ⟨a, p⟩ := reg e
  obtain ⟨b, q⟩ := reg ((1 - e * a) * (d * f))
  have z : (1 - e * a) * e = 0 := by rw [one_sub_mul, p, sub_self]
  generalize hw : (1 - e * a) * (d * f) = w at q
  refine ⟨(1 - w * b) * (1 - e * a) * (f * (1 - b * w)), ?_, fun φ x ⟨t, k⟩ => ⟨φ (a * f - a * (d * f) * b * (1 - e * a) * f) * x, φ (b * (1 - e * a) * f) * x, ?_⟩⟩
  · rw [← Op.rk_range, ← img_range, Tuples.rk_img]
    refine excess_mono₃ ?_ (sup_le ?_ ?_)
    · refine le_inf (sub ..) (Tuples.img_le_iff.1 ?_)
      rw [img_range, show d * (f * (1 - b * w)) = e * (a * (d * f) * (1 - b * w)) by linear_combination (norm := noncomm_ring) hw * (1 - b * w) - q]; exact sub ..
    · exact ker (by rw [mul_assoc, z, mul_zero])
    · rw [img_range]; exact ker (by rw [mul_assoc, hw, one_sub_mul, q, sub_self])
  have : φ w * x = 0 := by rw [← hw, map_mul, mul_assoc, k, ← mul_assoc, ← map_mul, z, map_zero, zero_mul]
  replace hw := congrArg φ hw
  simp only [map_mul, map_sub, RingHom.map_one] at hw ⊢
  linear_combination (norm := noncomm_ring) (1 - φ w * φ b) * (1 - φ e * φ a) * φ f * φ b * this - hw * (φ b * (1 - φ e * φ a) * φ f * x)

end

variable {B : Ground} {P J ρ : Type} [Limit.Divisors P] [Countable J] {d : ℕ} {X : Model P d} {Y : X.Over} {H : (convex P).Convex} {A : B.Tame tripleUltrafilter} [Fintype ρ] [DecidableEq ρ]
  {deg : ρ → Deg H} {a b u Q : Deg H} {y : Subring.center Y.Ring} {f : Y.C →ₒ B.E} {𝒰 : Ultrafilter J} {m : ℕ}

theorem Ground.Cell.Cover.isEven {c : B.Cell 𝒰} (V : c.Cover) [Consts Y.C (Op (c.Λ m).L)] (h : V.cell.IsEven f m) : c.IsEven f m := fun x a e => by
  have k := (V.sum m a).2
  have l := lies_ev (Variety.emb Y.C (Op (c.Λ m).L) x)
  simp only [show V.ρ m a = _ from h x a e, Weak.Piece.sum_apply, fun i => (l.apart ((V.lies m).1 i).2 disjoint_halves).commute.right_comm, ← sum_mul, Weak.Piece.total, one_mul] at k
  exact sub_eq_zero.1 (norm_eq_zero.1 ((norm_hom (moveHom Weak.Mean.halfOddEmbedding) _).symm.trans (norm_eq_zero.2 ((map_sub ..).trans
    (sub_eq_zero.2 (k.symm.trans (Weak.Mean.move_self l (by simp)).symm))))))

namespace Inner
variable {R : Inner Y H A} (h : B.SplitsAt tripleUltrafilter) {c : B.Cell tripleUltrafilter} [Consts Y.C (Op (c.Λ m).L)] (thick : R.IsThick) (based : R.IsBased f)

local notation "𝐊" => Op (Values.L (Ground.Cell.Λ c m))

section
variable (V : c.Cover) (plain : V.cell.IsEven f m) {Z : X.Over} [Consts Z.C (Op (c.Λ m).L)] (U : Weak.Under (Op (c.Λ m).L) Z Y) (C : Weak.Conversion Z (Op (c.Λ m).L))

include h thick based plain in
theorem le_rk_of_box (box : B.Cell tripleUltrafilter) (same : ∀ x, ‖box.ρ m x‖ = B.rank tripleUltrafilter m x) {ω Δ : ℝ} (g : ample H a) (cv : Limit.IsConvex u.1) (Δ0 : 0 ≤ Δ)
    (thin : ∀ s, Joins a (a + u) s → IsUnit (Y.seq s) → Mx.rk (R.act a a 1) ≤ Mx.rk (R.on box m a (a + u) s) + ω) (grow : Mx.rk (R.act (a + u) (a + u) 1) ≤ Mx.rk (R.act a a 1) + Δ) :
    (R.rows h c m).Kernels a u (V.k * (3 * ω + Δ)) := fun s n unit => by
  have up := (ample H).add g cv; have k := cut h thick based V plain
  have : (R.rows h V.cell m).Kernels a u ω := fun s n unit => by
    have j : Joins a (a + u) fun _ => s := ⟨isConvex_of_ample g, isConvex_of_ample up, fun _ => mem_step n a⟩
    rw [R.dim_rows h _ m g, R.rows_act h _ m g up, Weak.Action.rk_map]
    exact (thin _ j (unit.map (Y.seq.comp (Pi.constRingHom ..)))).trans (add_le_add
      (h.rk_le box m (x := (R.act a _ _).map A.ι) (R.isLocal j) V.cell fun x => (same x).trans ((V.diffuse m).rank x).symm) le_rfl)
  replace := this.cut k.all (Weak.Cut.growth (k.apart · |>.2) Δ0 (by simpa only [R.dim_rows h _ m g, R.dim_rows h _ m up])) s n unit
  rwa [Weak.Rows.dim, Weak.Rows.cut_act, Weak.Rows.cut_act, k.eq (mem_step n a), k.eq (Y.all.one_mem_sub a), Weak.Action.rk_map, Weak.Action.rk_map] at this

end

namespace Folding
variable {h} (F : R.Folding deg) (p : R.Poles h) (plain : c.IsEven f m) {e e' : Op (c.Λ m).L}

def sub (e : 𝐊) (a : Deg H) : Submodule 𝐊ᵐᵒᵖ (Fin (R.n a) → 𝐊) := Mx.img ((R.rows h c m).act a a 1) ⊓ F.hull p c m e a

variable {S : Matrix ρ ρ Y.Ring} (mem : ∀ i j, S i j ∈ Y.all.sec ↑(deg i - deg j)) (scalar : Lies ∅ (steady mem).1)
include scalar

variable {thick based plain} {Y' : X.Over} {φ : Op (c.Λ m).L →+* Y'.C} {N : Weak.Rows Y'.C (ample H) R.n Y'.all.sec} {W : Finset (Deg H)} {η : ℝ} {ω : ℝ → ℝ}
  (n : (action h thick based plain).Near (F.sub p e) (F.sub p e') φ N Q W η ω) (k : F.IsKept p c m e) (k' : F.IsKept p c m e') (good : ∀ i, ample H (deg i) ∧ deg i ∈ W)
  (steps : ∀ i l, S i l = 0 ∨ deg l + Q = deg i) {i : ρ}
include k k' good steps

end Folding

end Inner

end FormsAsCovers.Summit.Prime
