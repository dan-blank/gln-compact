import GaussianModel.MaassForms.TwoLegs.Boxes.Defs
import GaussianModel.MaassForms.Line.Sites.Equidistribution

noncomputable section
namespace Maass.Legs.Theta
open GaussianFoundations GaussianFoundations.Galois Filter Topology MeasureTheory Set Line Adelic
open scoped Classical

variable {ℓ : ℕ} [Fact ℓ.Prime] {L : Lin} [World L] {δ ε M : ℝ}

instance : IsProbabilityMeasure (volume.restrict Legs.square) := ⟨by simp [Legs.square, Real.volume_pi_Ico]⟩

def re : Plane ℓ →+ Fin 2 → ℝ := (AddMonoidHom.fst ℝ (Af ℓ)).compLeft _

@[fun_prop] theorem continuous_re : Continuous (re (ℓ := ℓ)) := continuous_pi fun i => (continuous_apply i).fst

@[simp] theorem re_realAddr (x) : re (realAddr ℓ x) = x := rfl

structure IsStrip (Λ : AddSubgroup (Plane ℓ)) : Prop where
  isOpen : IsOpen (Λ : Set (Plane ℓ))
  real (x) : realAddr ℓ x ∈ Λ
  compact {K} : IsCompact K → IsCompact (re ⁻¹' K ∩ (Λ : Set (Plane ℓ)))

structure Marking (μ : Plane ℓ → L.Sub Unit) (M δ : ℝ) : Prop where
  pos : 0 < M
  rk_eq {v} : μ v ≠ ⊤ → rk (μ v) = 1 / 2
  outer : ∀ ε > 0, ∃ D : Div ℓ, D.mass ≤ M * (1 + ε) ∧ ∀ v, μ v ≠ ⊤ → 1 ≤ D v
  inner : ∀ ε > 0, ∃ (I : Finset (L.Sub Unit)) (D : L.Sub Unit → Div ℓ), (∀ Y ∈ I, Y ≠ ⊤ ∧ Y ∈ range μ ∧ ∀ v, D Y v ≤ 1 ∧ (D Y v ≠ 0 → μ v = Y)) ∧
    M * (1 - ε) ≤ ∑ Y ∈ I, (D Y).mass ∧ ∀ {Ω : Lin} [Tensor Ω] (j : SitedFieldEmbedding L Ω) (Z), M * (rk Z / 2 - δ - ε) ≤ ∑ Y ∈ I, (D Y).mass * exc Z (j Y)

end Maass.Legs.Theta
