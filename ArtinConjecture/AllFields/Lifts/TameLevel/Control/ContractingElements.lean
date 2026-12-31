import ArtinConjecture.AllFields.Lifts.TameLevel.Control.ContractingHeckeOperators
import ArtinConjecture.AllFields.Lifts.TameLevel.Control.Levels
import ArtinConjecture.AllFields.Lifts.TameLevel.OrdinaryHomologyDefs
noncomputable section
open CategoryTheory NumberField Filter Topology ArtinAllFieldsProofs.P3_11
open scoped Classical Pointwise
open AdelicSymplecticBasics (Pl Fv)
open ArithmeticGroupCohomology (GLa GLq rationalToAdelicGL₅ localToAdelicGL localComponentGL)
namespace ArtinAllFields.GaloisLifts.TameLevel.TameControl
open Top Top.InductionDescent₂ Classicality₂ Classicality₂.ClassicalControl
open ArtinAllFieldsLemmas.TriangularLevelData (IsCongruentOneModPrimePower)
open ArtinAllFieldsLemmas.SchwartzCongruenceSubgroups (lowerUnitriangular)
open MulAction
variable {K : Type} [Field K] [NumberField K] {p N b : ℕ} {v : Pl K} {x : GL (Fin N) (Fv K v)} {t : Fin N → (Fv K v)ˣ}

theorem finite_of_open {J : Subgroup (GL (Fin N) (Fv K v))} (o : IsOpen (J : Set (GL (Fin N) (Fv K v)))) (le : J ≤ SymplecticTransfer.IntegralGLSubgroup v (Fin N)) (x : _ ⧸ J) : (orbit J x).Finite := by
  have := QuotientGroup.discreteTopology o
  exact (SymplecticTransfer.integralGLSubgroup_compact.image (f := fun g : GL (Fin N) (Fv K v) => g • x) (by fun_prop)).finite_of_discrete.subset fun _ ⟨j, e⟩ => ⟨j, le j.2, e⟩

theorem open_big : IsOpen (big N b v : Set (GL (Fin N) (Fv K v))) := Subgroup.isOpen_mono principal_le_big isOpen_principal₂

theorem mem_up : x ∈ upU ↔ it x ∈ lowerUnitriangular _ N := Subgroup.mem_comap

theorem pos_low (h : Antitone fun i => ‖(t i).1‖) : Pos (big N b v) (lowerUnitriangular _ N) (Loc.diag t) := by
  have con {t : Fin N → (Fv K v)ˣ} {x} (m : x ∈ big N b v) (h : ∀ i j, x.1 i j ≠ 0 → ‖(t i).1‖ ≤ ‖(t j).1‖) : Loc.diag t * x * (Loc.diag t)⁻¹ ∈ big N b v := by
    obtain ⟨s, hs, m⟩ := m
    have := diag_conj_mem_principal m (t := t) (by simpa [val_diag] using h)
    exact ⟨s, hs, by simpa only [mul_assoc, ← map_inv, ← map_mul, mul_comm s] using this⟩
  refine ⟨⟨fun n => ?_, fun n m l => con m fun i j ne => h (not_lt.1 (mt (l.1 i j) ne))⟩, fun j m => ?_, finite_of_open open_big big_le _⟩
  · simpa only [mem_up, map_mul, map_inv, it_diag_eq_inv, invTranspose_invTranspose₁₁, inv_inv] using diag_conj_mem_upU_iff t⁻¹ (it n)
  obtain ⟨L, l, D, d, U, u, rfl⟩ := exists_ldu_decomposition_of_mem_big m
  refine ⟨L, ⟨principal_le_big l.2, l.1⟩, ?_⟩
  simpa [mul_assoc] using mul_mem (con (t := t⁻¹) d.2 fun i j ne => by rw [of_not_not (mt (mem_diag.1 d.1 (i := i) (j := j)) ne)])
    (con (t := t⁻¹) (principal_le_big u.2) fun i j ne => by simpa [inv_le_inv₀] using h (a := i) (b := j) (not_lt.1 fun l => ne ((mem_upperUnipotent_iff₂.1 u.1).1 l)))

def tail (v : Pl K) (i : Fin N) : Fin N → (Fv K v)ˣ := ∏ j ∈ Finset.Ici i, Pi.mulSingle j (heckeUniformizer v)

end ArtinAllFields.GaloisLifts.TameLevel.TameControl
