import AnabelianGeometry.ProPGrothendieckConjecture.MeasureValuedCocycles.Statements.TestFunctions
import AnabelianGeometry.ProPGrothendieckConjecture.MeasureValuedCocycles.Measures.PadicContinuity

noncomputable section
namespace ProPGrothendieck.MeasureValuedCocycles
open Multiplicative
section
variable (p : ℕ) [Fact p.Prime]
structure freeGroupQuotientIndex where
  N : Subgroup (FreeGroup (Fin 2))
  no : N.Normal
  fi : Finite (FreeGroup (Fin 2) ⧸ N)
  pg : IsPGroup p (FreeGroup (Fin 2) ⧸ N)
variable {p}
def freeGroupQuotient (N : freeGroupQuotientIndex p) : Type := FreeGroup (Fin 2) ⧸ N.N
instance instGroupFreeGroupQuotient (N : freeGroupQuotientIndex p) : Group (freeGroupQuotient N) := haveI := N.no; QuotientGroup.Quotient.group N.N
instance instTopologicalSpaceFreeGroupQuotient (N : freeGroupQuotientIndex p) : TopologicalSpace (freeGroupQuotient N) := ⊥
instance instDiscreteTopologyFreeGroupQuotient (N : freeGroupQuotientIndex p) : DiscreteTopology (freeGroupQuotient N) := ⟨rfl⟩
instance instFiniteFreeGroupQuotient (N : freeGroupQuotientIndex p) : Finite (freeGroupQuotient N) := N.fi
def padicHomPair (N : freeGroupQuotientIndex p) : Type := Fin 2 → (Multiplicative ℤ_[p] →ₜ* freeGroupQuotient N)
variable (p) in
abbrev freeQuotientProduct : Type := ∀ N : freeGroupQuotientIndex p, padicHomPair N → freeGroupQuotient N
def evalPadicHomPair (i : Fin 2) (t : Multiplicative ℤ_[p]) : freeQuotientProduct p := fun _ ι => ι i t
variable (p) in
def evaluationClosure : Subgroup (freeQuotientProduct p) := (Subgroup.closure (Set.range fun z : Fin 2 × Multiplicative ℤ_[p] => evalPadicHomPair z.1 z.2)).topologicalClosure
instance instIsProfiniteGroupEvaluationClosure : Pf (evaluationClosure p) :=
  have : CompactSpace (evaluationClosure p) := isCompact_iff_compactSpace.1 (Subgroup.isClosed_topologicalClosure _).isCompact
  {}
theorem exists_padicHom_apply_one_of_pow_prime_pow_eq_one {D : Type} [Group D] [TopologicalSpace D] (u : D) (k : ℕ) (h : u ^ p ^ k = 1) :
    ∃ c : Multiplicative ℤ_[p] →ₜ* D, c (ofAdd 1) = u := by
  have h2 (n : ℕ) : u ^ (n % p ^ k) = u ^ n := (pow_eq_pow_mod n h).symm
  refine ⟨{ toFun t := u ^ (PadicInt.toZModPow k (toAdd t)).val
            map_one' := by simp
            map_mul' s t := by simp [ZMod.val_add, h2, pow_add]
            continuous_toFun := (((isLocallyConstant_toZModPow₉ k).comp_continuous continuous_toAdd).comp fun z => u ^ z.val).continuous }, ?_⟩
  change u ^ (PadicInt.toZModPow k (1 : ℤ_[p])).val = u
  rw [map_one, ZMod.val_one_eq_one_mod, h2, pow_one]
end

end ProPGrothendieck.MeasureValuedCocycles
