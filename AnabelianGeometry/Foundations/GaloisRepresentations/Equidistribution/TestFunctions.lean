import AnabelianGeometry.Foundations.GaloisRepresentations.Equidistribution.WeightZeroSystems
noncomputable section
open Classical
namespace PadicSections.G.FunctionFieldLanglands.LocalSystemEquidistribution
open HE
def Cut {ka K : Type} [Field ka] [Field K] [Algebra ka K] (C : FunctionFieldLanglands.CoordinateChart K) (S' : ValuationSubringSet K) (v : MvPolynomial (Fin C.m) ka) : Prop :=
  ∀ s z, ValuationLiesOverPoint C s z → (MvPolynomial.aeval z v ≠ 0 ↔ below s ∉ S')
def CutE : Prop := ∀ (ka K : Type) [Field ka] [Field K] [Algebra ka K] (C : FunctionFieldLanglands.CoordinateChart K) (S S₁ : ValuationSubringSet K) (v₁ : MvPolynomial (Fin C.m) ka), IsAdmissibleCurveCoordinates C ka S → S₁.Finite →
  MvPolynomial.aeval C.t v₁ ≠ 0 → ∃ S' v, S ∪ S₁ ⊆ S' ∧ S'.Finite ∧ v₁ ∣ v ∧ Cut C S' v
def EquidistributionPlaceCorrespondence : Prop := ∀ (ka kb ka' K : Type) [Field ka] [Field kb] [Field ka'] [Field K] [Algebra ka K] [Algebra ka kb] [Algebra ka ka'] [Algebra ka' kb] [IsScalarTower ka ka' kb] [IsAlgClosure ka kb]
  (C : FunctionFieldLanglands.CoordinateChart K) (S : ValuationSubringSet K) (j : kb →ₐ[ka] Cl K) (c : ℕ), IsAdmissibleCurveCoordinates C ka S → 1 ≤ c → Module.finrank ka ka' = c →
  ∃ (A : Type) (_ : CommRing A) (_ : IsDomain A) (_ : Algebra ka' A) (t : Fin C.m → A) (i : FractionFieldGaloisGroup A ≃ₜ* ConstantExtensionFixingSubgroup C c), Algebra.adjoin ka' (Set.range t) = ⊤ ∧ Algebra.trdeg ka' A = 1 ∧
    (∀ g, Geo g ↔ (i g : GK K) ∈ barPart C.p (⊤ : Subgroup (GK K))) ∧ (∃ g : FractionFieldGaloisGroup A, Deg ka' g 1) ∧ (∀ a₁ : A, a₁ ≠ 0 → ∃ v : MvPolynomial (Fin C.m) ka, MvPolynomial.aeval C.t v ≠ 0 ∧ a₁ ∣ v.eval₂ ((algebraMap ka' A).comp (algebraMap ka ka')) t) ∧
    ∀ (S' : ValuationSubringSet K) (v : MvPolynomial (Fin C.m) ka) (a : A), S ⊆ S' → S'.Finite → Cut C S' v → a = v.eval₂ ((algebraMap ka' A).comp (algebraMap ka ka')) t →
      Nice ka' A a ∧ (∀ n, 1 ≤ n → Set.BijOn (fun z k => j (z (t k))) (RationalPointsOfBasicOpen ka' kb a n) (RationalChartPoints C S' (c * n))) ∧
        ∀ (z : A →ₐ[ka'] kb) g, z a ≠ 0 → (Frb z 0 g ↔ ∃ (b : ℕ) (s : _), ValuationLiesOverPoint C s (th C (c * b) fun k => j (z (t k))) ∧ InertAt (i g : GK K) s) ∧
          ∀ n, 1 ≤ n → (Frb z n g ↔ ∃ (b : ℕ) (s : _), ValuationLiesOverPoint C s (th C (c * b) fun k => j (z (t k))) ∧ Fr C.p (i g : GK K) s (C.f * (c * n)) ∧ Rat n z)
end PadicSections.G.FunctionFieldLanglands.LocalSystemEquidistribution
