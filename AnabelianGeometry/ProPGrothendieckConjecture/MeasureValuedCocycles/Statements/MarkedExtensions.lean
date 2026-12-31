import AnabelianGeometry.ProPGrothendieckConjecture.MeasureValuedCocycles.Statements.OnePlaceOverPrime

noncomputable section
namespace ProPGrothendieck.MeasureValuedCocycles
open NumberField AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal
open AbsoluteGrothendieck.SecondMomentDistributions (ProP)
open AbsoluteGrothendieck.CuspedSurfaceGroupWeights (MarkSys)
open AbsoluteGrothendieck.LocalLinesDensityOne (Kb AbsGaloisGroup₂ Eps Gam Geo IsPlaceOverPoint AtI Ine)
open AbsoluteGrothendieck.L0 (Qb)
open AbsoluteGrothendieck.GenusZeroProLGluing (IsPadicPower₂ Fre chi Can IsEmbeddingOverBase Iso IsMarkedExtensionIso)
open AbsoluteGrothendieck.ThricePuncturedLine (G1E IsProLTripodExtension CjP)
variable (l : ℕ) [Fact l.Prime]
section
variable {k : Type} [Field k] {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
def Mx {n : ℕ} (s : AbsGaloisGroup₂ k →* Equiv.Perm (Fin n)) (pr : E →* AbsGaloisGroup₂ k) (x : Fin n → pr.ker) : Prop := Continuous pr ∧ Function.Surjective pr ∧
  ∀ (e : E) (c : Fin n), ∃ g : pr.ker, IsPadicPower₂ l (x (s (pr e) c)) (chi l k (pr e) : ℤ_[l]) (g * MulAut.conjNormal e (x c) * g⁻¹)
variable {Ω : Type} [Field Ω] [Algebra k Ω] [Algebra (RatFunc k) Ω]
omit [Fact l.Prime] in
def InY (y : Fin 3 → Ω) (γ : Ω ≃ₐ[RatFunc k] Ω) : Prop := ∃ h : γ ∈ Geo k Ω,
  ∀ V : Subgroup (Geo k Ω), V.Normal → IsOpen (V : Set (Geo k Ω)) → (∃ a : ℕ, V.index = l ^ a) →
    (∀ (δ : Geo k Ω) (O : ValuationSubring Ω), Ine k O δ.1 → (AtI k O ∨ ∃ a, IsPlaceOverPoint k O a ∧ ∀ c, a ≠ y c) → δ ∈ V) → (⟨γ, h⟩ : Geo k Ω) ∈ V
def TrY (pr : E →* AbsGaloisGroup₂ k) (x : Fin 3 → pr.ker) (ε : ℕ+ → Kb k) (h : ℤ_[l]ˣ) (y : Fin 3 → Kb k) (ι : Kb k →+* Ω) : Prop :=
  ∃ π : (Ω ≃ₐ[RatFunc k] Ω) →* E, Continuous π ∧ Function.Surjective π ∧ (∀ (γ : Ω ≃ₐ[RatFunc k] Ω) (z : Kb k), ι (pr (π γ) z) = γ (ι z)) ∧
    (∀ γ, π γ = 1 ↔ InY l (ι ∘ y) γ) ∧ ∀ c, (∃ ν : Ω ≃ₐ[RatFunc k] Ω, Can k (fun M : ℕ+ => ι (ε M)) (ι (y c)) ν) ∧
      ∀ ν : Ω ≃ₐ[RatFunc k] Ω, Can k (fun M : ℕ+ => ι (ε M)) (ι (y c)) ν → CjP l pr (x c) h (π ν)
end
end ProPGrothendieck.MeasureValuedCocycles
