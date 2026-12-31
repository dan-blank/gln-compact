import GaussianModel.Foundations.Motives.ArtinInduction.Casimir

noncomputable section
namespace GaussianFoundations.Motives.Induction
open GaussianFoundations.Lie Set Filter MeasureTheory
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [IsLie G] {g x : G}

variable (G) in
abbrev Component := G ⧸ Subgroup.normalClosure (range (Exp (G := G)))

instance : DiscreteTopology (Component G) := QuotientGroup.discreteTopology (isOpen_of_Exp_mem fun X => Subgroup.subset_normalClosure ⟨X, rfl⟩)
instance : Fintype (Component G) := @Fintype.ofFinite _ finite_of_compact_of_discrete

@[simp] theorem coe_Exp (X : Alg G) : ((Exp X : G) : Component G) = 1 := (QuotientGroup.eq_one_iff _).2 (Subgroup.subset_normalClosure ⟨X, rfl⟩)

def coset (c : Component G) : Set G := {x | x = c}

@[simp] theorem mem_coset {c} : x ∈ coset c ↔ x = c := Iff.rfl

variable [MeasurableSpace G] [BorelSpace G] {ν : Measure G}

end GaussianFoundations.Motives.Induction
