import Mathlib
import AnabelianGeometry.Foundations.FundamentalGroups.GenericTower.Basic
import AnabelianGeometry.Foundations.FinitenessOfRationalPoints.DivisorClasses.DegreeZeroClasses
import AnabelianGeometry.Foundations.FundamentalGroups.Descent.FiniteData
import AnabelianGeometry.Foundations.Assembly.FiniteClasses.AbstractFrame

noncomputable section

namespace PadicSections
namespace G
namespace FrattiniFrame

open B LabelledGroupData

def frattiniSeries₂ (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] (l : ℕ) :
    ℕ → Subgroup G
  | 0 => ⊤
  | j + 1 => (Subgroup.normalClosure ({x | ∃ y ∈ frattiniSeries₂ G l j, x = y ^ l} ∪
      {x | ∃ a ∈ frattiniSeries₂ G l j, ∃ c ∈ frattiniSeries₂ G l j, x = a * c * a⁻¹ * c⁻¹})).topologicalClosure

instance frattiniSeries_normal (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] (l : ℕ) :
    ∀ j, (frattiniSeries₂ G l j).Normal
  | 0 => by rw [frattiniSeries₂]; infer_instance
  | _ + 1 => by
    rw [frattiniSeries₂]
    exact Subgroup.is_normal_topologicalClosure _

variable {k L A : Type} [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A]

def labelledPlaces {n s : ℕ} (S : Fin n → HPlace k L) (P : Fin s → HPlace k L) : Set (HPlace k L) :=
  Set.range S ∪ Set.range P

def IsRes (l : ℕ) {S₀ S₁ : Set (HPlace k L)} (si : towerGaloisGroup₂ k L A l S₁) (ta : towerGaloisGroup₂ k L A l S₀) :
    Prop :=
  ∀ (y : twT k L A l S₀) (y' : twT k L A l S₁), (y' : A) = (y : A) →
    ((ta y : twT k L A l S₀) : A) = ((si y' : twT k L A l S₁) : A)

def IsCanonicalGeneratorAtLevel (l b : ℕ) {S : Set (HPlace k L)} (ze : k) (W : towerPlace k L A l S) (si : towerGaloisGroup₂ k L A l S) :
    Prop :=
  si ∈ twStab W ∧ ∀ V : HPlace k L, W.1.comap (algebraMap L _) = V.1 → ∀ t : L, IsUnif V t →
    ∀ (m : ℤ) (y : twT k L A l S), y ≠ 0 →
      W.1.valuation (y ^ (l ^ b) * algebraMap L _ t ^ (-m)) = 1 →
      W.1.valuation (si y / y - algebraMap L _ (algebraMap k L ze) ^ m) < 1


structure Fam where
  I : Type
  k : Type
  L : I → Type
  A : I → Type
  [fk : Field k]
  [fL : ∀ i, Field (L i)]
  [fA : ∀ i, Field (A i)]
  [akL : ∀ i, Algebra k (L i)]
  [aLA : ∀ i, Algebra (L i) (A i)]
  p : ℕ
  g : ℕ
  l : ℕ
  n : ℕ
  m : ℕ
  b : ℕ
  Q : Type
  [gQ : Group Q]
  S : ∀ i, Fin n → HPlace k (L i)
  nu : ∀ i, towerGaloisGroup₂ k (L i) (A i) l (Set.range (S i)) →* Q
  ze : I → k

attribute [instance] Fam.fk Fam.fL Fam.fA Fam.akL Fam.aLA Fam.gQ

variable (F : Fam)

structure MarkedFamilyMember where
  i : F.I
  s : ℕ
  P : Fin s → HPlace F.k (F.L i)
  inj : Function.Injective P
  off : ∀ a c, P a ≠ F.S i c

end FrattiniFrame
end G
end PadicSections
