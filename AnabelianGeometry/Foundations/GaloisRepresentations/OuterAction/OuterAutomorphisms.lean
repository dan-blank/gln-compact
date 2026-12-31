import Mathlib
import AnabelianGeometry.Foundations.GaloisRepresentations.OuterAction.GeneralBase

noncomputable section

namespace PadicSections
namespace G
namespace PuncturedLineOuterAction

open TwoAdicTowerPoints UnramifiedTowerFamily B HR GenusZeroSpecialisation Fin0
open scoped Pointwise

section

variable {F A O : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [Group A] [TopologicalSpace A]
  [Group O] [TopologicalSpace O] (l : ℕ) (ev : A →* MulAut F) (pr : A →* O) {n : ℕ} (c : Fin n → F)

def IsCenterlessOuterQuotient : Prop :=
  (∀ z : F, (∀ y, z * y = y * z) → z = 1) ∧ Function.Injective ev ∧
    (Continuous fun q : A × F => ev q.1 q.2) ∧ (∀ f : F, MulAut.conj f ∈ ev.range) ∧ Continuous pr ∧
    Function.Surjective pr ∧ ∀ α : A, pr α = 1 ↔ ∃ f : F, ev α = MulAut.conj f

def MkF {k' : Type} [Field k'] (b : Fin n → Option k') (al : MarkedLineGaloisGroup l b ≃ₜ* F) : Prop :=
  ∀ i, ∃ W : towerPlace k' (RatFunc k') (AlgebraicClosure (RatFunc k')) l (ptS b),
    twOverSet k' (RatFunc k') {V | OverPt (b i) V} _ W.1 ∧
    ∃ f : F, (twStab W).map al.toMulEquiv.toMonoidHom =
      MulAut.conj f • (Subgroup.zpowers (c i)).topologicalClosure

def IsOuterClassOfTowerMap {k' : Type} [Field k'] (b : Fin n → Option k') (al : MarkedLineGaloisGroup l b ≃ₜ* F) (ph : MarkedLineTower l b ≃+* MarkedLineTower l b)
    (o : O) : Prop :=
  ∃ α : A, pr α = o ∧ ∀ σ σ' : MarkedLineGaloisGroup l b, twIsConj ph σ σ' → al σ' = ev α (al σ)

def IsUnramifiedLineFrobeniusAction {K : Type} [Field K] (S : Set (ValuationSubring K)) (ρ : HE.GK K →* O) : Prop :=
  Continuous ρ ∧
  (∀ (g : HE.GK K) (α : A) (i : Fin n), pr α = ρ g → ∃ f : F,
    (Subgroup.zpowers (c i)).topologicalClosure.map (ev α).toMonoidHom =
      MulAut.conj f • (Subgroup.zpowers (c i)).topologicalClosure) ∧
  ∀ u : ValuationSubring (HE.Cl K), Off S u → (∀ i : HE.GK K, HE.InertAt i u → ρ i = 1) ∧
    ∃ (b : Fin n → Option (ClosureResidueField u)) (al : MarkedLineGaloisGroup l b ≃ₜ* F) (g : HE.GK K) (ph : MarkedLineTower l b ≃+* MarkedLineTower l b),
      PtNorm b ∧ (∀ i, Option.map (fun x => x ^ GenusZeroNumberField.nrm u) (b i) = b i) ∧ MkF l c b al ∧
      HE.FrobAt g u ∧ FixesLineCoordinate l b ph ∧ ActsAsPowOnConstants l b (GenusZeroNumberField.nrm u) ph ∧ IsOuterClassOfTowerMap l ev pr b al ph (ρ g)

def IsPuncturedLineAction₂ {K : Type} [Field K] (ρ : HE.GK K →* O) (a : Fin n → Option (HE.Cl K)) : Prop :=
  PtNorm a ∧ Fixed a ∧ ∃ al : MarkedLineGaloisGroup l a ≃ₜ* F, MkF l c a al ∧
    ∀ e : TowerAutPairGroup l a, IsOuterClassOfTowerMap l ev pr a al e.1.2 (ρ e.1.1)

end

def GeO (l : ℕ) (K : Type) [Field K] (S : Set (ValuationSubring K)) (X : Set (HE.Cl K)) : Prop :=
  ∀ (F A O : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F]
    [Group A] [TopologicalSpace A] [IsTopologicalGroup A] [CompactSpace A] [T2Space A] [TotallyDisconnectedSpace A]
    [Group O] [TopologicalSpace O] [IsTopologicalGroup O] [CompactSpace O] [T2Space O] [TotallyDisconnectedSpace O]
    (ev : A →* MulAut F) (pr : A →* O), IsCenterlessOuterQuotient ev pr →
  ∀ n : ℕ, 3 ≤ n → ∀ (c : Fin n → F) (ρ : HE.GK K →* O), IsUnramifiedLineFrobeniusAction l ev pr c S ρ →
    ∃ a : Fin n → Option (HE.Cl K), IsPuncturedLineAction₂ l ev pr c ρ a ∧ (∀ i : Fin n, 3 ≤ i.1 → ∃ x ∈ X, a i = some x) ∧
      ∀ a' : Fin n → Option (HE.Cl K), IsPuncturedLineAction₂ l ev pr c ρ a' → a' = a

end PuncturedLineOuterAction
end G
end PadicSections
