import GaussianModel.Foundations.Motives.Reductions.Basic
import GaussianModel.Foundations.Ultralimits.Product

noncomputable section
namespace GaussianFoundations.Motives
open Lin.Sub Sheaf Places MeasureTheory
open Integers (placesOver)
variable {L : Lin} [World L] [Sheaves L] [Places L] [Locals L] {ι κ : Type} [Finite ι] [Finite κ] (D : PrimeDivisors L Nat.Primes)
  (p : Nat.Primes) {Δ a : ℝ} {v : L.Place} {F : L.Sheaf ι}

variable (q : 0 < Δ) (F)
include q

def Global : Families fun v : L.Place => Loc v (Δ * D.ord p v) where
  Mem {ι} _ Z := ∃ F, (ideal (Δ • D.div p)).pow ι ≤ F ∧ ∀ᵐ v ∂placesOver D p, Z v = imAt v _ F
  top := ⟨⊤, by simp⟩
  inf := fun ⟨F, l, e⟩ ⟨G, l', e'⟩ => ⟨F ⊓ G, le_inf l l', by
    filter_upwards [e, e', ae_liesOver D p] with v e e' o
    rw [e, e', o.regular.imAt_inf (mul_pos q o.pos) (o.smul q.le) le_rfl F l']⟩
  map {_ _ _ _ f _} := fun ⟨F, _, e⟩ => ⟨F.map f ⊔ _, le_sup_right, by
    filter_upwards [e, ae_liesOver D p] with v e o
    have k := mul_pos q o.pos
    simp [e, o.regular.imAt_ideal k (o.smul q.le), twistAt_eq_bot k]⟩
  comap {_ _ _ _ f _} := fun ⟨F, l, e⟩ => ⟨F.comap f, (pow_le_comap _ f).trans (comap_mono f l), by
    filter_upwards [e, ae_liesOver D p] with v e o
    rw [e, o.regular.imAt_comap (mul_pos q o.pos) (o.smul q.le) le_rfl f l]⟩

end GaussianFoundations.Motives
