import AnabelianGeometry.ProPGrothendieckConjecture.MarkedExtensions.FrobeniusGroupData
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.Statements.GaussPoint

noncomputable section
namespace ProPGrothendieck.MarkedExtensions₂.M
open Multiplicative ProPGrothendieck.MeasureValuedCocycles ProPGrothendieck.CuspidalExtension IntermediateField Polynomial
open ProPGrothendieck.SurfaceActionWeightCriterion (LiesOverGaussPoint ClosedProPSurfaceGroup)
open ProPGrothendieck.SenTheoryCharts (Qb)
section
variable {p : ℕ} [Fact p.Prime] {g n : ℕ} {B F E Ω : Type} [Group B] [TopologicalSpace B] [Group F] [TopologicalSpace F] [Group E] [TopologicalSpace E] [Field Ω] {χ : B →* ℤ_[p]ˣ}
def IsActionOfLift (M : Mx χ g n F E) (b : B) (κ : F → F) : Prop := ∃ e, M.π e = b ∧ ∀ q, M.j (κ q) = e * M.j q * e⁻¹
def IsZariskiDenseSetOfMaps (a b : Fin g → F) (Γ : Set (F → F)) : Prop := ∃ l : Fin g ⊕ Fin g → F →ₜ* Multiplicative ℤ_[p], (∀ k i, (l k (Sum.elim a b i)).toAdd = if i = k then 1 else 0) ∧
  ∀ f : MvPolynomial ((Fin g ⊕ Fin g) × (Fin g ⊕ Fin g)) ℚ_[p], (∀ c ∈ Γ, f.eval (fun x => ((l x.2 (c (Sum.elim a b x.1))).toAdd : ℚ_[p])) = 0) →
    ∀ A ∈ Matrix.symplecticGroup (Fin g) ℚ_[p], f.eval (fun x => A x.1 x.2) = 0
def IsInertiaMap (O : ValuationSubring Ω) (s : Ω → Ω) : Prop := ∀ y ∈ O, O.valuation (s y - y) < 1
def Gd {L : Type} [Field L] [Algebra L Ω] {χ : (Ω ≃ₐ[L] Ω) →* ℤ_[p]ˣ} (M : Mx χ g n F E) (c : Finset Ω) : Prop := ∀ O : ValuationSubring Ω, (c : Set Ω) ⊆ O → ∀ s : Ω ≃ₐ[L] Ω, IsInertiaMap O s → IsActionOfLift M s id
end
def ForAllTranscendentalElements (T : ∀ (K L : Type) [Field K] [Field L] [Algebra K L], L → Prop) : Prop := ∀ (K L : Type) [Field K] [IsAlgClosed K] [Field L] [Algebra K L] (x : L), Transcendental K x → T K L x
def GaussPoints₂ : Prop := ForAllTranscendentalElements fun K L _ _ _ x => ∀ O : ValuationSubring K, (∃ R, LiesOverGaussPoint O x R) ∧ ∀ R, LiesOverGaussPoint O x R → (∀ f : K[X], (aeval x f ∈ R ↔ ∀ i, f.coeff i ∈ O) ∧ (R.valuation (aeval x f) < 1 ↔ ∀ i, O.valuation (f.coeff i) < 1)) ∧
  (∀ u ∈ K⟮x⟯, u ∈ R → ∃ f h : K[X], aeval x f ∈ R ∧ R.valuation (aeval x h) = 1 ∧ u = aeval x f / aeval x h) ∧ ∀ z : L, IsAlgebraic K⟮x⟯ z → z ≠ 0 → ∃ a, R.valuation (algebraMap K L a * z) = 1
def IrreducibilitySpreadsOut : Prop := ∀ (K : Type) [Field K] [IsAlgClosed K] (P : K[X][X]), P.Monic → Irreducible P → ∃ c : Finset K, ∀ A : Subring K, (c : Set K) ⊆ A → ∃ P' : A[X][X], P'.Monic ∧
  P'.map (mapRingHom A.subtype) = P ∧ ∀ (k : Type) [Field k] (φ : A →+* k), Irreducible (P'.map (mapRingHom φ))
def PowerBasisAtGaussPoints : Prop := ForAllTranscendentalElements fun K L _ _ _ x => ∀ z : L, IsAlgebraic K⟮x⟯ z → ∃ c : Finset K, ∀ (O : ValuationSubring K) R, (c : Set K) ⊆ O → LiesOverGaussPoint O x R → z ∈ R ∧
  ∀ u ∈ K⟮x, z⟯, u ∈ R → ∃ f : K⟮x⟯[X], (∀ i, (f.coeff i).1 ∈ R) ∧ u = aeval z f
def DecompositionGroupResidueField : Prop := ∀ (L Ω : Type) [Field L] [CharZero L] [Field Ω] [Algebra L Ω] [IsAlgClosure L Ω] (R : ValuationSubring Ω), ∃ (K Ω₀ D : Type) (_ : Field K) (_ : Field Ω₀) (_ : Algebra K Ω₀) (_ : IsAlgClosure K Ω₀)
  (_ : Group D) (_ : TopologicalSpace D) (_ : Pf D) (π : R →+* Ω₀) (i : D →ₜ* (Ω ≃ₐ[L] Ω)) (r : D →ₜ* (Ω₀ ≃ₐ[K] Ω₀)), Function.Surjective π ∧ (∀ y, π y = 0 ↔ R.valuation y < 1) ∧
    (∀ z, z ∈ (algebraMap K Ω₀).range ↔ ∃ y : R, y.1 ∈ (algebraMap L Ω).range ∧ π y = z) ∧ (∀ s, s ∈ Set.range i ↔ SurfaceActionWeightCriterion.PreservesValuationSubring₃ s R) ∧ Function.Surjective r ∧ (∀ d (y z : R), z = i d y → π z = r d (π y)) ∧
    (∀ (p : ℕ) [Fact p.Prime], (p : K) ≠ 0 → ∀ d, cy p K Ω₀ (r d) = cy p L Ω (i d)) ∧ (∀ z, IsOfFinOrder z → ∃ y, IsOfFinOrder y ∧ π y = z) ∧
    ∀ A : ValuationSubring Ω₀, ∃ O : ValuationSubring Ω, (∀ y : R, y.1 ∈ O ↔ π y ∈ A) ∧ ∀ d, IsInertiaMap A (r d) → IsInertiaMap O (i d)
def MM : Prop := ∀ (p : ℕ) [Fact p.Prime] (g : ℕ), p ≠ 2 → 2 ≤ g → ∃ (l : ℕ) (_ : Fact l.Prime) (K Ω F E : Type) (_ : Field K) (_ : Algebra (ZMod l) K) (_ : Field Ω) (_ : Algebra K Ω) (_ : IsAlgClosure K Ω)
  (_ : Group F) (_ : TopologicalSpace F) (_ : Pf F) (_ : Group E) (_ : TopologicalSpace E) (_ : Pf E) (_ : Pf (Ω ≃ₐ[K] Ω)) (M : Mx (cy p K Ω) g 0 F E) (t : K) (c : Finset Ω), l ≠ p ∧ Transcendental (ZMod l) t ∧ (ZMod l)⟮t⟯ = ⊤ ∧ Gd M c ∧
    IsZariskiDenseSetOfMaps (p := p) M.S.a M.S.b {κ | ∃ s, IsActionOfLift M s κ ∧ ∀ y, IsOfFinOrder y → s y = y}
end ProPGrothendieck.MarkedExtensions₂.M
