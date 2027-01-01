import GaussianModel.MaassForms.TwoLegs.Theta.DivisorApproximation
import GaussianModel.MaassForms.TwoLegs.Theta.LimitInequalities
import GaussianModel.MaassForms.TwoLegs.Theta.FrameReduction
import GaussianModel.MaassForms.Line.Sites.Modulus

noncomputable section
namespace Maass.Legs.Theta
open GaussianFoundations GaussianFoundations.Galois Filter Topology Finset Line Adelic
open scoped Classical BigOperators

variable {ℓ : ℕ} [Fact ℓ.Prime] {τ : Scale} {F : Type} [Field F] [NumberField F] {L k : Lin} [World L] [Tensor k] {𝓜 : Matrices τ F Adic.Admissible L}
  {𝒱 : Ultrafilter ℕ} {hat : Point (FieldUltrapower 𝒱 L) k} {δ ε M s c : ℝ} {μ : Plane ℓ → L.Sub Unit} {j : ℤ} {X : ℕ → Marked F L} {z : F} {R : Set Site}

theorem Marking.pull (h : Marking μ M δ) (g : GL (Fin 2) (𝔸 ℓ)) : Marking (fun v => μ (g • v)) (M / modulus g) δ := by
  have p := modulus_pos g
  refine ⟨div_pos h.pos p, h.rk_eq, fun ε e => ?_, fun ε e => ?_⟩
  · obtain ⟨D, m, l⟩ := h.outer ε e
    exact ⟨Line.pull g D, by grw [mass_pull, m, div_mul_eq_mul_div], fun _ => l _⟩
  obtain ⟨I, D, a, b, c⟩ := h.inner ε e
  refine ⟨I, fun Y => Line.pull g (D Y), fun Y m => ?_, ?_, fun j Z => ?_⟩
  · obtain ⟨t, ⟨v, e⟩, l⟩ := a Y m
    exact ⟨t, ⟨g⁻¹ • v, by simpa only [smul_inv_smul]⟩, fun _ => l _⟩
  all_goals simp only [mass_pull, div_mul_eq_mul_div, ← sum_div]; gcongr ?_ / _
  exact c j Z

variable (e : (Fin 2 → ℚ) ≃ F)

def sample (r : ℤ) (D : Div ℓ) : F →₀ ℝ := .equivMapDomain e <| .ofSupportFinite (fun a => if a ∈ disc ℓ r then D (addr ℓ a) else 0) <|
  (finite_sites (hasCompactSupport_div D) r 0).subset fun a h => by
    obtain ⟨m, n⟩ := Classical.not_imp.1 (mt ite_eq_right_iff.2 h)
    exact ⟨m, subset_tsupport _ (by rwa [zero_add])⟩

@[simp] theorem sample_apply (r) (D : Div ℓ) (a) : sample e r D (e a) = if a ∈ disc ℓ r then D (addr ℓ a) else 0 := by
  simp [sample, Finsupp.ofSupportFinite_coe]

def AreBoxes (μ : Plane ℓ → L.Sub Unit) (j : ℤ) (X : ℕ → Marked F L) : Prop := ∀ (m : ℕ) a, X m (e a) = if a ∈ disc ℓ (m + j) then μ (addr ℓ a) else ⊤

variable {e}

variable (E : ExactLine 𝓜) (he : ∀ a, e a = a 0 - z * a 1) {P : ℕ → Polys 𝓜} {T : Frame k (Shift ℓ) (Plane ℓ)} {C : Curve k (Shift ℓ) (Plane ℓ)}

include E he

omit E he in
structure IsTheta (C : Curve k (Shift ℓ) (Plane ℓ)) (emb : SitedFieldEmbedding L k) (μ : Plane ℓ → L.Sub Unit) (M s c : ℝ) (R : Set Site) (O : ℝ → Set (Plane ℓ))
    (B : Set (Plane ℓ)) (A : Plane ℓ → k.Sub Unit) : Prop where
  countable : R.Countable
  nhds : ∀ ε > 0, O ε ∈ 𝓝 0
  far : B ∈ cocompact _
  on_mark (v) : On R (μ v)
  on : ∀ v ∈ B, On R (A v)
  rk_eq : ∀ v ∈ B, rk (A v) = 1 / 2
  sections : ∀ w > s * M, ∃ T ∈ C.frames, T.width = w ∧ Disjoint R T.sites ∧ ∃ S ≤ T.K 0, T.unit * (w / 2 - s * M * (1 / 4 - c ^ 2)) ≤ rk S ∧
    (∀ (D : Div ℓ), ∀ Y ∈ Set.range μ, (∀ v, D v ≤ s ∧ (D v ≠ 0 → μ v = Y)) → S ≤ T.K D ⊔ emb Y) ∧
    ∀ ε > 0, ∀ α : Profile (Shift ℓ), (∀ x, α (shift x) ≠ 0 → x ∈ O ε ∧ α (shift x) ≤ ε * s) → ∀ v ∈ B,
      exc S (T.K (α.about v) ⊔ A v) ≤ 9 * ε * (T.unit * α.mass)

variable {emb : SitedFieldEmbedding L k} (le : (𝒱 : Filter ℕ) ≤ atTop) (br : Bridge (FieldUltraproduct.ultra 𝒱 _) hat 𝓜 z C) (const : ∀ Y, (red hat fun _ => Y) = emb Y)
  (h : Marking μ M δ) (b : AreBoxes e μ j X) (s0 : 0 < s) (o : ∀ v, On R (μ v)) (cR : R.Countable)
  (big : ∀ᶠ m in atTop, c * (s * #(X m).support) ≤ count 𝓜 (X m) s (s * #(X m).support / 2))
include const b o

include le br h s0 cR big

end Maass.Legs.Theta
