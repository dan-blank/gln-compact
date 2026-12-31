import Functoriality.SmallRank.TraceFormula.UnitaryComparison.Defs
import Functoriality.SmallRank.Lattices.ClassNumberFiniteness.AdelicLatticeFiniteness
import Functoriality.SmallRank.Algebra.CentralSimpleAlgebras.OrdersInSplitAlgebra
import Functoriality.SmallRank.AutomorphicForms.CuspidalBasics.IdeleClassCompactness
import Functoriality.SmallRank.Adeles.AdelicGroups.CompactQuotient
section

open scoped NumberField TensorProduct Matrix Topology Classical
open IsDedekindDomain NumberField AutomorphyLiftingStatement MeasureTheory DefiniteUnitaryGroup Filter
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryTraceComparison.AdelicTopologyLemmas
variable {n : ℕ} {E : Type} [Field E] [NumberField E] [IsCMField E]
  {B : Type} [DivisionRing B] [Algebra E B] [StarRing B] [StarModule E B] [FiniteDimensional E B]
  {C : AdConj E} {S : Finset (Pl E)} (Z : Setup n B C S) (A : Arch n (E := E) B)

instance lcB : LocallyCompactSpace (Ad E ⊗[E] B) :=
  (linHomeo ((Module.finBasis E B).baseChange (Ad E)).equivFun).isClosedEmbedding.locallyCompactSpace
instance scB : SecondCountableTopology (Ad E ⊗[E] B) :=
  (linHomeo ((Module.finBasis E B).baseChange (Ad E)).equivFun).secondCountableTopology

theorem unitsProj_continuous (w : Pl E) : Continuous (prF (E := E) (B := B) w) := Continuous.units_map _ (continuous_auxiliary w)
variable (L : Lev E)
end UnitaryTraceComparison.AdelicTopologyLemmas
end
end
section

open scoped NumberField TensorProduct Matrix Topology Classical
open IsDedekindDomain NumberField AutomorphyLiftingStatement MeasureTheory DefiniteUnitaryGroup Filter
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryTraceComparison.AdelicTopologyLemmas
variable {n : ℕ} {E : Type} [Field E] [NumberField E] [IsCMField E]
  {B : Type} [DivisionRing B] [Algebra E B] [StarRing B] [StarModule E B] [FiniteDimensional E B]
  {C : AdConj E} {S : Finset (Pl E)} (Z : Setup n B C S) (A : Arch n (E := E) B)

theorem two_comm (h : AdelicAlgebraUnits A) : Commute (two A) h :=
  Prod.ext (funext fun i => Units.ext (Matrix.scalar_commute (2 : ℂ) (fun _ => Commute.all _ _) (h.1 i).val))
    (by simp [two])
theorem mem_Gam {g : AdelicAlgebraUnits A} : g ∈ Gam A ↔ ∃ (k : ℤ) (b : Bˣ), g = two A ^ k * rationalToAdelicUnits A b := by
  let T : Subgroup (AdelicAlgebraUnits A) :=
    { carrier := {g | ∃ (k : ℤ) (b : Bˣ), g = two A ^ k * rationalToAdelicUnits A b}
      one_mem' := ⟨0, 1, by simp⟩
      mul_mem' := by
        rintro _ _ ⟨k, b, rfl⟩ ⟨l, c, rfl⟩
        refine ⟨k + l, b * c, ?_⟩
        rw [map_mul, zpow_add, mul_assoc, mul_assoc, ← mul_assoc (rationalToAdelicUnits A b),
          ← ((two_comm A _).zpow_left l).eq, mul_assoc]
      inv_mem' := by
        rintro _ ⟨k, b, rfl⟩
        exact ⟨-k, b⁻¹, by rw [((two_comm A _).zpow_left _).eq, mul_inv_rev, map_inv, zpow_neg]⟩ }
  refine ⟨fun h => (sup_le ?_ ?_ : Gam A ≤ T) h, ?_⟩
  · rintro _ ⟨b, rfl⟩; exact ⟨0, b, by simp⟩
  · rintro _ ⟨k, rfl⟩; exact ⟨k, 1, by simp⟩
  · rintro ⟨k, b, rfl⟩
    exact mul_mem (Subgroup.mem_sup_right ⟨k, rfl⟩) (Subgroup.mem_sup_left ⟨b, rfl⟩)
theorem cnt : Countable (Gam A) := by
  have : Countable B := (Module.finBasis E B).equivFun.injective.countable
  have : Countable Bˣ := Units.val_injective.countable
  refine ((Set.countable_range fun p : ℤ × Bˣ => two A ^ p.1 * rationalToAdelicUnits A p.2).mono fun g h => ?_).to_subtype
  obtain ⟨k, b, e⟩ := (mem_Gam A).1 h
  exact ⟨(k, b), e.symm⟩
include Z
omit Z
end AdelicTopologyLemmas
open AdelicTopologyLemmas

end UnitaryTraceComparison
end
end
