import ArtinConjecture.SolubleLayers.CharacterMainConjecture.DeepCyclotomicTwists.TensorEstimate
noncomputable section
namespace ArtinSoluble.C.Deep
open Filter Topology IsUltrametricDist PadicHodge.G P.DeRhamPeriods₂
open PadicHodge hiding io
open scoped Nat
variable {p : ℕ} [hp : Fact p.Prime] (z : P.Roots p) {t y y' : BdRPlus p} {r M : ℝ} {j n : ℕ} {s : Γ p} {H : Subgroup (Γ p)}
  {δ δ' θ : Γ p → (Qp p)ˣ} {h h' : Γ p → Qp p} {ϖ : Qp p} (hH : IsOpen (H : Set (Γ p)))
attribute [local irreducible] Bd
open P (toPadicComplex₂)
open PadicHodge.W (dD dD_injective sD_d)

include hH

theorem IsCyc.wt (c : IsCyc H n θ) : P.wt (δ * θ) s = P.wt δ s := by
  unfold P.wt P.wtHom
  congr 1; ext a
  simp only [hasWeight_iff_eventually_conj_coboundary]
  exact exists_congr fun _ => eventually_congr ((c.one hH).mono fun g e => by rw [Pi.mul_apply, e, mul_one])

variable (hδ : P.IsChar H δ) (hw : P.wt δ s = -j)
include hδ hw

end ArtinSoluble.C.Deep
