import AnabelianGeometry.ProPGrothendieckConjecture.Statement

noncomputable section
namespace ProPGrothendieck
open IntermediateField
section
variable (p : ℕ) [Fact p.Prime] {Q : Type} [Group Q] [TopologicalSpace Q] {n : ℕ} (x : Fin n → Q)
def IsProPPuncturedSphereGroup : Prop := 3 ≤ n ∧ (List.ofFn x).prod = 1 ∧ ∀ (P : Type) [Group P] [Finite P], IsPGroup p P → ∀ ξ : Fin n → P, (List.ofFn ξ).prod = 1 →
  ∃! t : Q →* P, IsLocallyConstant t ∧ t ∘ x = ξ
def IsPuncturedLineAction [IsTopologicalGroup Q] {k κ : Type} [Field k] [Field κ] [Algebra k κ] (R : (κ ≃ₐ[k] κ) → (Q → Q) → Prop) (a : Fin n → k) : Prop := Function.Injective a ∧
  ∃ (Ω : Type) (_ : Field Ω) (_ : Algebra k Ω) (_ : IsAlgClosed Ω) (M : IntermediateField k Ω) (z : M) (θ : κ →ₐ[k] Ω) (h : Ge M →* Q),
    k⟮z.1⟯ = M ∧ Transcendental k z ∧ Algebra.IsAlgebraic M Ω ∧
    Continuous h ∧ Function.Surjective h ∧ h.ker = MaxProPUnramifiedKernel M {W | ∃ i, W.valuation (z - algebraMap k M (a i)) < 1} p ∧
    (∀ i, ∃ V, IsPlaceTrivialOnConstants k V ∧ V.valuation (z - algebraMap k Ω (a i)) < 1 ∧ h '' {s | ∀ y ∈ V, V.valuation (s.1 y - y) < 1} = (Subgroup.zpowers (x i)).topologicalClosure) ∧
    ∀ (s : Ω ≃ₐ[M] Ω) σ c, (∀ y, θ (σ y) = s (θ y)) → R σ c → ∃ q, ∀ u v : Ge M, v.1 = s * u.1 * s⁻¹ → h v = q * c (h u) * q⁻¹
variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] (F : IntermediateField K Ω)
def LiesOverRationalPointOutside (D : Set (ValuationSubring F)) (V : ValuationSubring Ω) : Prop :=
  IsPlaceTrivialOnConstants K V ∧ V.comap (algebraMap F Ω) ∉ D ∧ ∀ f ∈ F, f ∈ V → ∃ c, V.valuation (f - algebraMap K Ω c) < 1
end
end ProPGrothendieck
