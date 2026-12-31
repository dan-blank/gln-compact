import Mathlib
import AnabelianGeometry.Foundations.FundamentalGroups.Specialization.Statement
import AnabelianGeometry.Foundations.Curves.GoodReduction.Statement
import AnabelianGeometry.Foundations.FundamentalGroups.GenericTower.GaloisStatements


noncomputable section

namespace PadicSections
namespace G
namespace HR

open B Pointwise

def GoodReductionData (l n g : ℕ) {k₁ L A : Type} [Field k₁] [Field L] [Algebra k₁ L] [Field A] [Algebra L A]
    (S : Fin n → HPlace k₁ L) (O : ValuationSubring k₁)
    (W : ValuationSubring (twT k₁ L A l (Set.range S)))
    {Lb Ab : Type} [Field Lb] [Field Ab] [Algebra (IsLocalRing.ResidueField O) Lb] [Algebra Lb Ab]
    (Sb : Fin n → HPlace (IsLocalRing.ResidueField O) Lb)
    (r : W →+* twT (IsLocalRing.ResidueField O) Lb Ab l (Set.range Sb))
    (be : towerGaloisGroup₂ k₁ L A l (Set.range S) ≃ₜ* towerGaloisGroup₂ (IsLocalRing.ResidueField O) Lb Ab l (Set.range Sb)) :
    Prop :=
  (∀ c : k₁, algebraMap L _ (algebraMap k₁ L c) ∈ W ↔ c ∈ O) ∧
  (∀ φ : twT k₁ L A l (Set.range S) ≃+* twT k₁ L A l (Set.range S),
    GrdKeeps O φ → GrdKeeps O φ.symm → W.comap φ.toRingHom = W) ∧
  IsHyperbolicCurveData (IsLocalRing.ResidueField O) Lb Ab g Sb ∧
  Function.Surjective r ∧ (∀ a : W, r a = 0 ↔ W.valuation (a : twT k₁ L A l (Set.range S)) < 1) ∧
  (∀ (c : k₁) (hc : c ∈ O) (h : algebraMap L _ (algebraMap k₁ L c) ∈ W),
    r ⟨_, h⟩ = algebraMap Lb _ (algebraMap _ Lb (IsLocalRing.residue O ⟨c, hc⟩))) ∧
  (∀ (x : L) (h : algebraMap L _ x ∈ W), ∃ y : Lb, r ⟨_, h⟩ = algebraMap Lb _ y) ∧
  (∀ y : Lb, ∃ (x : L) (h : algebraMap L _ x ∈ W), r ⟨_, h⟩ = algebraMap Lb _ y) ∧
  (∀ (σ : towerGaloisGroup₂ k₁ L A l (Set.range S)) (a : W) (h : σ a ∈ W), r ⟨σ a, h⟩ = be σ (r a)) ∧
  ∀ (i : Fin n) (Wp : towerPlace k₁ L A l (Set.range S)), twOverSet k₁ L {S i} _ Wp.1 →
    ∃ Wq : towerPlace (IsLocalRing.ResidueField O) Lb Ab l (Set.range Sb),
      twOverSet (IsLocalRing.ResidueField O) Lb {Sb i} _ Wq.1 ∧
      (twStab Wp).map be.toMulEquiv.toMonoidHom = twStab Wq

end HR
end G
end PadicSections
