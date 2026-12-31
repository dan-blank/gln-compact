import Functoriality.SmallRank.GaloisRepresentations.FontaineMazurCompatibleSystems.Statement
import Functoriality.SmallRank.Statements.GaloisRepresentations.ConjugateSelfDual

open scoped NumberField Polynomial Matrix
open Polynomial NumberField IsDedekindDomain DworkFamily.St

noncomputable section
namespace AutomorphyLifting.LiftingStatements
abbrev LadicAlgClValuationRing (l : ℕ) [Fact l.Prime] : ValuationSubring (Ql l) := (Valued.v : Valuation (Ql l) NNReal).valuationSubring
abbrev ladicResidueField (l : ℕ) [Fact l.Prime] : Type := IsLocalRing.ResidueField (LadicAlgClValuationRing l)
variable {l n : ℕ} [Fact l.Prime]
def gen (r : AbsGaloisRat → GL (Fin n) (LadicAlgClValuationRing l)) : Rep l n := fun g => Matrix.GeneralLinearGroup.map (LadicAlgClValuationRing l).subtype (r g)
def red (r : AbsGaloisRat → GL (Fin n) (LadicAlgClValuationRing l)) : AbsGaloisRat → GL (Fin n) (ladicResidueField l) :=
  fun g => Matrix.GeneralLinearGroup.map (IsLocalRing.residue (LadicAlgClValuationRing l)) (r g)
structure Adequate (S : Set (GL (Fin n) (ladicResidueField l))) : Prop where
  h1 : ∀ c : GL (Fin n) (ladicResidueField l) → ladicResidueField l, (∀ g ∈ S, ∀ h ∈ S, c (g * h) = c g + c h) → ∀ g ∈ S, c g = 0
  h1_adjoint : ∀ c : GL (Fin n) (ladicResidueField l) → Matrix (Fin n) (Fin n) (ladicResidueField l),
    (∀ g ∈ S, ∀ h ∈ S, ∃ a : ladicResidueField l, c (g * h) = c g + g.val * c h * g⁻¹.val + a • 1) →
    ∃ X, ∀ g ∈ S, ∃ a : ladicResidueField l, c g = g.val * X * g⁻¹.val - X + a • 1
  span : Submodule.span (ladicResidueField l) {x | ∃ g ∈ S, ¬ l ∣ orderOf g ∧ x = g.val} = ⊤
def normalisedHeckePolynomial {F : Fld} [NumberField F] (n : ℕ) (v : HeightOneSpectrum (𝓞 F)) (a : Multiset ℂ) : ℂ[X] :=
  (a.map fun z => X - C ((Real.sqrt (RamanujanSelberg.q v) : ℂ) ^ (n - 1) * z)).prod
def Match {F : Fld} [NumberField F] (ι : Ql l ≃+* ℂ) (φ : RamanujanSelberg.G F n → ℂ) (ρ : Rep l n)
    (Rel : (Ql l)[X] → (Ql l)[X] → Prop) : Prop :=
  ∃ B : Finset ℕ, ∀ (P : Ideal Zb) (v : HeightOneSpectrum (𝓞 F)), P.IsMaximal → Off B P →
    v.asIdeal = P.under (𝓞 F) → ∃ a : Multiset ℂ, RamanujanSelberg.Sat v φ a ∧ ∀ s, IsFrob F P s →
      Rel (ρ s⁻¹).val.charpoly ((normalisedHeckePolynomial n v a).map ι.symm.toRingHom)
end AutomorphyLifting.LiftingStatements
