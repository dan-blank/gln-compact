import GaussianModel.FormsAsCovers.ShtukaSquare.Homogeneity.Defs

noncomputable section
namespace FormsAsCovers.Blur.Homog
open GaussianFoundations.Laurent QuaternionForms Filter Topology
open scoped ENNReal

theorem sum_le_sup {O M E : Type} [Ring O] [AddCommGroup M] [Module O M] (G : Gauge O) {X Z : E → Submodule O M} {P : Submodule O M}
    (h : ∀ e e', e' ≠ e → X e ≤ Z e') (p : ∀ e, P ≤ Z e) (s : Finset E) : ∑ e ∈ s, G (X e) (Z e) ≤ G (s.sup X) P := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert e s n ih =>
    rw [Finset.sum_insert n, Finset.sup_insert, sup_comm, G.sup_left, add_comm]
    exact add_le_add ih (G.anti_right (sup_le (Finset.sup_le fun e' m => h e' e fun q => n (q ▸ m)) (p e)))

namespace Lattices
variable {R ℬ E : Type} [Sections R] {Y : Space R} (V : Lattices Y ℬ) {o b : ℬ} {σ τ s : R} {a c w t T r r' : ℝ} {η : ℝ≥0∞}

structure Inside (b o : ℬ) : Prop where
  A (a r : ℝ) : V.A o a r ≤ V.A b a r
  L (t r : ℝ) : V.L o t r ≤ V.L b t r

variable {V} {b : E → ℬ}

variable [Fintype E] (i : ∀ e, V.Inside (b e) o) (l : ∀ e, V.L (b e) t r ≤ V.L o t 0) (p : 0 ≤ r') (h : σ ∈ V.A o w 0)
include i l p h

end Lattices
end FormsAsCovers.Blur.Homog
