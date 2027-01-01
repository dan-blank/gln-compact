import Mathlib
import AnabelianGeometry.Foundations.Curves.GoodReduction.Defs
import AnabelianGeometry.Foundations.FundamentalGroups.GenericTower.Defs

noncomputable section

namespace PadicSections
namespace G

open PadicSections.B PadicSections.V

section
variable (k L A F : Type) [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A] [Algebra k A]
  [IsScalarTower k L A] [Field F] [Algebra A F] [Algebra L F]

def IsBaseChangeFunctionField : Prop :=
  IsAlgClosed k ∧ IsFunField k L ∧ IsAlgClosed A ∧ Algebra.IsAlgebraic L A ∧
  (∀ c : k, algebraMap A F (algebraMap k A c) = algebraMap L F (algebraMap k L c)) ∧
  (∀ (ι : Type) (b : ι → L), LinearIndependent k b →
    LinearIndependent A (fun i => algebraMap L F (b i))) ∧
  IntermediateField.adjoin A (Set.range (algebraMap L F)) = ⊤

def ConstantAndGenericPlaces (S : Set (HPlace k L)) : Set (HPlace A F) :=
  {P | (∃ V ∈ S, P.1.comap (algebraMap L F) = V.1) ∨
    ∀ a : L, P.1.valuation (algebraMap L F a - algebraMap A F (algebraMap L A a)) < 1}
end

def RankOneOverPlace : Prop :=
  ∀ (k L A : Type) [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A] [Algebra k A]
    [IsScalarTower k L A], IsAlgClosed k → IsFunField k L → IsAlgClosed A →
    Algebra.IsAlgebraic L A → ∀ (O : ValuationSubring A) (z : HPlace k L),
    O.comap (algebraMap L A) = z.1 →
      IsClosedEquicharRankOneValuedField A O ∧ (∀ c : k, algebraMap k A c ∈ O) ∧
      ∀ b : IsLocalRing.ResidueField O, ∃ c : k, ∃ h : algebraMap k A c ∈ O,
        IsLocalRing.residue O ⟨_, h⟩ = b

def ConstantReductionRankOne : Prop :=
  ∀ (k Om : Type) [Field k] [IsAlgClosed k] [Field Om] [Algebra k Om] (O : ValuationSubring Om),
    IsClosedEquicharRankOneValuedField Om O → (∀ c : k, algebraMap k Om c ∈ O) →
    (∀ b : IsLocalRing.ResidueField O, ∃ c : k, ∃ h : algebraMap k Om c ∈ O,
      IsLocalRing.residue O ⟨_, h⟩ = b) →
    ∀ (L : Type) [Field L] [Algebra k L] [Algebra (IsLocalRing.ResidueField O) L],
      (∀ (c : k) (h : algebraMap k Om c ∈ O),
        algebraMap (IsLocalRing.ResidueField O) L (IsLocalRing.residue O ⟨_, h⟩) =
          algebraMap k L c) →
      IsFunField k L →
    ∀ (F : Type) [Field F] [Algebra Om F] [Algebra L F],
      (∀ c : k, algebraMap Om F (algebraMap k Om c) = algebraMap L F (algebraMap k L c)) →
      (∀ (ι : Type) (b : ι → L), LinearIndependent k b →
        LinearIndependent Om (fun i => algebraMap L F (b i))) →
      IntermediateField.adjoin Om (Set.range (algebraMap L F)) = ⊤ →
      ∃ G : GoodRed Om O F L, (∀ a : L, ∃ h : algebraMap L F a ∈ G.A, G.res ⟨_, h⟩ = a) ∧
        G.NoDefect ∧
        (∀ (ι : Type) (b : ι → L), LinearIndependent k b → ∀ (s : Finset ι) (c : ι → Om),
          (∑ i ∈ s, algebraMap Om F (c i) * algebraMap L F (b i)) ∈ G.A ↔ ∀ i ∈ s, c i ∈ O) ∧
        (∀ (xi : L →ₐ[k] Om) (P : HPlace Om F),
          (∀ a : L, P.1.valuation (algebraMap L F a - algebraMap Om F (xi a)) < 1) →
          ∀ W : HPlace (IsLocalRing.ResidueField O) L, W.1 = O.comap xi.toRingHom → G.RedAt P W) ∧
        (∀ (P : HPlace Om F) (Q : HPlace (IsLocalRing.ResidueField O) L),
          P.1.comap (algebraMap L F) = Q.1 → G.RedAt P Q)

end G
end PadicSections
