import GaussianModel.AllRanks.Theta.GeneralPoints
import GaussianModel.AllRanks.Theta.RatioDivisor
namespace Grand
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology
variable {Ω L : Lin} [Tensor Ω] [Complete Ω] [IsRich Ω] [World L] {G : HaarGroup} {P : Type} [MulAction G P] [Points G P] {C : Curve Ω G P}
  {v : C.Var} {ι : Type} [Finite ι] {X : Ω.Sub ι} {s t δ c ε : ℝ}

def Mean.Absorbs (M : Mean P) (π : P → P) (c : ℝ) : Prop := ∀ ⦃f s⦄, (∀ y, 0 ≤ f y) → M.Le f s → M.Le (fun y => f (π y)) (c * s)

namespace General
variable (H : General v L)

def HasShifts : Prop := ∃ c s, H.Le c s ∧ ∀ᶠ y in H.filter, ∃ τ : v.Hom v (.refl G), ∀ ⦃ι : Type⦄ [Finite ι] ⦃X : Ω.Sub ι⦄,
  (v.const X → τ.emb X = X) ∧ (v.field X → v.val y (τ.emb X) = v.val v.base X) ∧ ∀ ⦃t δ⦄, H.Size X t δ → H.Size (τ.emb X) (c y * t) (c y * δ)

structure IsTheta (σ : G → ℝ) (ρ : G → InvertibleMatrixClass L) (s : ℝ) (Θ : ℕ → Auto Ω) : Prop where
  field (j) : v.field (Θ j).1.graph
  divisor : HasDivisor v v.base σ atTop Θ
  values {K : Set G} : IsCompact K → Disjoint K (tsupport σ) → ∀ ε > 0, ∀ᶠ j in atTop, ∀ u ∈ K,
    relDisc (H.emb (v.val (u • v.base) (Θ j).1.graph)) (ρ u) ≤ ε
  cauchy : H.sizes.Agree atTop (fun p : ℕ × ℕ => matrixClass (Θ p.1)) fun p => matrixClass (Θ p.2)
  size : H.sizes.Within atTop (fun j => matrixClass (Θ j)) s

variable {H}

theorem Size.of_absorbs {π : P → P} {Y : Ω.Sub ι} (h : H.Size X s δ) (a : H.Absorbs π c) (y : v.field Y)
    (e : ∀ᶠ z in H.filter, v.val z Y = v.val (π z) X) : H.Size Y (c * s) (c * δ) :=
  ⟨y, fun Λ p => ((a (fun _ => tiltHt_nonneg p _) (h.le Λ p)).trans (by linarith)).mono (e.mono fun z e => by rw [tilt, e])⟩

protected theorem Size.tr {g : G} (h : H.Size X s δ) (a : H.Absorbs (g • ·) c) : H.Size (v.tr g X) (c * s) (c * δ) :=
  h.of_absorbs a (v.field_tr g h.1) (.of_forall fun y => v.val_tr g y h.1)

namespace IsTheta
variable {σ : G → ℝ} {ρ : G → InvertibleMatrixClass L} {Θ : ℕ → Auto Ω} (h : H.IsTheta σ ρ s Θ)
include h

theorem eventually_size (l : s < t) (p : 0 < δ) : ∀ᶠ j in atTop, H.Size (Θ j).1.graph t δ := (h.size.eventually l p).mono fun _ => sizes_mtx_iff_size_graph.1

theorem eventually_near (p : 0 < ε) : ∃ n, ∀ i ≥ n, ∀ j ≥ n, H.Size (Θ i * (Θ j)⁻¹).1.graph ε ε ∧ H.Size ((Θ j)⁻¹ * Θ i).1.graph ε ε :=
  have ⟨n, k⟩ := eventually_atTop_prod_self'.1 (h.cauchy _ (half_pos p))
  ⟨n, fun i a j b => add_halves ε ▸ size_mul_inv (k i a n le_rfl) (k j b n le_rfl)⟩

end IsTheta
end General
end Grand
