import GaussianModel.Foundations.Galois.GeneralPosition.Main
import GaussianModel.Foundations.Classes.PartialEmbeddings

noncomputable section
namespace GaussianFoundations.Moduli.Height
open Lin.Sub Galois
variable {L Ω : Lin} {ι κ α : Type} [Finite ι] [Finite κ] {P : Class L} {X Y : L.Sub ι} {a : ℝ}

structure Cost (P : Class L) where
  toFun : ∀ {ι : Type} [Finite ι], L.Sub ι → ℝ
  nonneg' {ι : Type} [Finite ι] {X : L.Sub ι} : P X → 0 ≤ toFun X
  top {ι : Type} [Finite ι] : toFun (⊤ : L.Sub ι) = 0
  map' {ι κ : Type} [Finite ι] [Finite κ] (f : Mat ι κ) {X : L.Sub ι} : P X → toFun (X.map f) ≤ toFun X
  comap' {ι κ : Type} [Finite ι] [Finite κ] (f : Mat κ ι) {X : L.Sub ι} : P X → toFun (X.comap f) ≤ toFun X
  sup_inf' {ι : Type} [Finite ι] {X Y : L.Sub ι} : P X → P Y → toFun (X ⊔ Y) + toFun (X ⊓ Y) ≤ toFun X + toFun Y

attribute [simp] Cost.top

structure Gauge (L : Lin) [Ranked L] extends Cost (⊤ : Class L) where
  le_dist {ι : Type} [Finite ι] (X Y : L.Sub ι) : toFun X ≤ toFun Y + dist Y X

section
variable [Ranked L] [Ranked Ω]

instance : CoeFun (Gauge L) fun _ => ∀ {ι : Type} [Finite ι], L.Sub ι → ℝ := ⟨fun p => @Cost.toFun _ _ p.toCost⟩

namespace Gauge
variable (p : Gauge L)

@[simp] theorem nonneg (X : L.Sub ι) : 0 ≤ p X := p.nonneg' trivial
theorem map (f : Mat ι κ) (X : L.Sub ι) : p (X.map f) ≤ p X := p.map' f trivial
theorem sup_inf (X Y : L.Sub ι) : p (X ⊔ Y) + p (X ⊓ Y) ≤ p X + p Y := p.sup_inf' trivial trivial
theorem sup (X Y : L.Sub ι) : p (X ⊔ Y) ≤ p X + p Y := by linarith [p.sup_inf X Y, p.nonneg (X ⊓ Y)]
theorem split {K K' : L.Sub ι} (e : K ⊔ K' = ⊤) (l : K ≤ X) (l' : K' ≤ Y) : p X + p Y ≤ p (X ⊓ Y) + p K + p K' := by
  have s := p.sup_inf K (X ⊓ Y); have t := p.sup K' (K ⊓ Y)
  rw [← inf_assoc, inf_eq_left.2 l, inf_comm X, ← sup_inf_assoc_of_le _ l, top_unique (e.ge.trans (sup_le_sup_left l' _)), top_inf_eq, inf_comm Y] at s
  rw [← sup_inf_assoc_of_le _ l', sup_comm, e, top_inf_eq] at t
  linarith

end Gauge
end

variable [Tensor L]

end GaussianFoundations.Moduli.Height
