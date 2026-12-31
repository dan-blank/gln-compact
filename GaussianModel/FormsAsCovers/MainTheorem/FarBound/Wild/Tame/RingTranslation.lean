import GaussianModel.FormsAsCovers.MainTheorem.FarBound.Wild.Tame.NullVectorImage
import GaussianModel.FormsAsCovers.MainTheorem.FarBound.Wild.Tame.BlockRanks
import GaussianModel.FormsAsCovers.ShtukaSquare.ModuleRanks.Models.FrameMatrix

noncomputable section

namespace FormsAsCovers.Summit.Far.Tame

open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Grand.Limit Filter Topology MulOpposite Model Model.Over Matrix Set _root_.FormsAsCovers.Summit.Near GenericFibreTheory.Rational
open GaussianFoundations.TestsBoundedBy (even odd spare)
open Submodule (span)

section
variable {K α ι : Type} [OpField K] [Fintype α] [Fintype ι]

def extent (v : ι → α → K) : ℝ := (Rk (span Kᵐᵒᵖ (range v)) ⊥).toReal

end

variable {P : Type} [Divisors P] {d : ℕ} {X : Model P d} {Y : X.Over} {H : (convex P).Convex} {𝕋 : EvenSiteBaseChange Y} {n : Deg H → ℕ} (R : Matrices Y.all 𝕋.base.C n)
  {a b u : Deg H} {s : Y.Ring} {η ρ r : ℝ} (J : Site ↪ Site) (γ : 𝔖) {D : P → ℝ} {m : ℕ}

def mv : Y.Ring →+* Y.Ring := (moveHom J).compLeft ℕ

theorem mv_mem (m : s ∈ Y.all.sec D) : mv J s ∈ Y.all.sec D :=
  let ⟨g, e⟩ := exists_move_on J (countable_range s); mem_of_eq_of_mem (funext fun n => e _ ⟨n, rfl⟩) (Y.hasSwaps.copy g m)

theorem mv_central (x : Subring.center Y.Ring) : mv J x.1 = x := funext fun n => by
  obtain ⟨g, e⟩ := exists_move_eq J (x.1 n)
  obtain ⟨θ, u, -, k⟩ := OpField.swaps g ∅ (fun _ => x.1 n) countable_empty nofun
  exact e.trans (u.mul_left_injective ((k 0).symm.trans (congrFun (Subring.mem_center_iff.1 x.2 fun _ => θ) n)))

def moved : Matrices Y.all 𝕋.base.C n := Matrices.map ⟨fun a b s => R.act a b (mv J s), fun p q => by rw [map_add, R.add (mv_mem J p) (mv_mem J q)],
  fun p q => by rw [map_mul, R.mul (mv_mem J p) (mv_mem J q)]⟩ (MulSemiringAction.toRingHom 𝔖 _ γ).toNonUnitalRingHom

theorem moved_mulVec (v) : (moved R J γ).act a b s *ᵥ (γ • v) = γ • (R.act a b (mv J s) *ᵥ v) :=
  funext fun i => (RingHom.map_mulVec (MulSemiringAction.toRingHom 𝔖 _ γ) (R.act a b (mv J s)) v i).symm

structure Shows (S : RamanujanBound.GrMod (Y.all.deg H) (Spaces 𝕋.base.Cᵐᵒᵖ)) : Prop where
  rk {a b : Deg H} {s} : s ∈ Y.all.sec ↑(b - a) → Mx.rk (R.act a b s) = RamanujanBound.rank (S.act a b (Y.all.of (b - a) s))
  scalars {α β : Type} [Fintype α] [Fintype β] {a b : Deg H} {x : α → β → Subring.center Y.Ring} : (∀ i j, (x i j).1 ∈ Y.all.sec ↑(b - a)) →
    blockMatrixRank (fun i j => mx (R.act a b (x i j))) = blockMatrixRank fun i j => S.act a b (Y.all.of (b - a) (x i j))

theorem rk_copy_le (m : s ∈ Y.all.sec ↑(b - a)) : Mx.rk (R.act a b (γ • s)) ≤ Mx.rk (R.act a b s) := by
  obtain ⟨θ, p, θ', q, -, e⟩ := Y.hasSwaps γ s
  have z {θ} (m : θ ∈ Y.all.sec 0) (a : Deg H) : θ ∈ Y.all.sec ↑(a - a) := by rwa [sub_self]
  grw [← e, ← R.mul (z q a) (Y.all.mul_mem_sub m (z p b)), ← R.mul m (z p b), Mx.rk_mul_le_left, Mx.rk_mul_le_right]

variable {R} {S : RamanujanBound.GrMod (Y.all.deg H) (Spaces 𝕋.base.Cᵐᵒᵖ)}

theorem Shows.moved (k : Shows R S) : Shows (moved R J γ) S where
  rk {a b s} m := (Mx.rk_map (φ := MulSemiringAction.toRingHom 𝔖 _ γ) (by simp) (R.act a b (mv J s))).trans <| by
    obtain ⟨g, e⟩ := exists_move_on J (countable_range s)
    rw [← k.rk m, show mv J s = g • s from funext fun n => e _ ⟨n, rfl⟩]
    exact (rk_copy_le R g m).antisymm (by simpa using rk_copy_le R g⁻¹ (Y.hasSwaps.copy g m))
  scalars {α β _ _ a b x} m := by
    rw [← k.scalars m, blockMatrixRank_eq_rk, blockMatrixRank_eq_rk]
    refine .trans (congrArg _ ?_) (Mx.rk_map (φ := MulSemiringAction.toRingHom 𝔖 _ γ) (by simp) _)
    exact Matrix.ext fun j i => congrArg (γ • R.act a b · j.2 i.2) (mv_central J _)

section
variable {J γ} (e : ∀ c : 𝕋.base.C, γ • ev (move J c) = ev c)
include e

theorem Commutes.moved {ξ} (o : Commutes R (h := a) ξ) : Commutes (moved R J γ) (γ • ξ) := fun c => by
  have k : mv J (Y.const c) = Y.const (move J c) := (funext fun n => (map_move J (fun s : Y.Ring => s n) (fun _ _ => rfl) _).symm).trans
    (map_move J Y.const (fun g x => funext fun n => map_smul (emb _ _) g (x n)) c).symm
  rw [moved_mulVec, k, o, map_move J (UltraPower.mk late) (fun _ _ => (UltraPower.smul_mk ..).symm), map_move J 𝕋.change.j (map_smul _)]
  ext; simp [e]

end

end FormsAsCovers.Summit.Far.Tame
