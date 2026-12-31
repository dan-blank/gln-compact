import Mathlib

noncomputable section

namespace PadicSections
namespace G
namespace NrLE

def ClosedLowerCentralTerm (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] (j : ℕ) : Subgroup G :=
  (Subgroup.lowerCentralSeries (⊤ : Subgroup G) (j - 1)).topologicalClosure

def ZpowersClosure {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {ι : Type} (x : ι → G)
    (i : ι) : Subgroup G :=
  (Subgroup.zpowers (x i)).topologicalClosure

def ConjugatorsAgreeModCentralTerm {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {ι : Type} (x : ι → G)
    (i0 : ι) (j : ℕ) (de : G ≃ₜ* G) (f : ι → G) : Prop :=
  (∀ i, de (x i) = f i * x i * (f i)⁻¹) ∧ ∀ i, f i * (f i0)⁻¹ ∈ ClosedLowerCentralTerm G j

def ExistsConjugatorAtDepth {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {ι : Type} (x : ι → G)
    (i0 : ι) (j : ℕ) (de : G ≃ₜ* G) : Prop :=
  ∃ f : ι → G, ConjugatorsAgreeModCentralTerm x i0 j de f

def Gen {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {ι : Type} (x : ι → G) :
    Prop :=
  (Subgroup.closure (Set.range x)).topologicalClosure = ⊤

def Ce {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {ι : Type} (x : ι → G) :
    Prop :=
  ∀ i, Subgroup.centralizer {x i} ≤ ZpowersClosure x i

def AbelianizationIndependence {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {ι : Type} (x : ι → G) :
    Prop :=
  ∀ i m, i ≠ m → ∀ z ∈ ZpowersClosure x i, ∀ w ∈ ZpowersClosure x m, z * w ∈ ClosedLowerCentralTerm G 2 → z = 1

def Sep (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] : Prop :=
  ∀ y : G, (∀ j, y ∈ ClosedLowerCentralTerm G j) → y = 1

def ConjugatorClassUnderConjugation : Prop :=
  ∀ (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G] (ι : Type)
    (x : ι → G) (i0 : ι), Gen x →
    ∀ (be : G ≃ₜ* G) (Q : ℕ) (g : ι → G), (∀ i, be (x i) = g i * x i ^ Q * (g i)⁻¹) →
    ∀ j, 1 ≤ j → ∀ (de : G ≃ₜ* G) (f : ι → G), ConjugatorsAgreeModCentralTerm x i0 j de f →
      ∃ f' : ι → G, ConjugatorsAgreeModCentralTerm x i0 j ((be.trans de).trans be.symm) f' ∧
        ∀ i, ((f' i * (f' i0)⁻¹) ^ (Q ^ j))⁻¹ * (f i * (f i0)⁻¹) ∈ ClosedLowerCentralTerm G (j + 1)

end NrLE
end G
end PadicSections
