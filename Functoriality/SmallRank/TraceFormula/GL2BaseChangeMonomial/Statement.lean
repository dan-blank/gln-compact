import Functoriality.SmallRank.TraceFormula.GL2BaseChangeGeometric.Statement
import Functoriality.SmallRank.AutomorphicForms.GL2BaseChange.Defs
import Functoriality.SmallRank.Adeles.AdelicGroups.IwasawaDecomposition
import Functoriality.SmallRank.LFunctions.ArtinConjecture.OpenKernel
import Functoriality.SmallRank.AutomorphicForms.CuspidalBasics.FiniteAdeles
import Functoriality.SmallRank.AutomorphicForms.FlathNumberField.AdeleRing
section
open NumberField Matrix MeasureTheory Filter Topology
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace CyclicBaseChange.E
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk WBC
open AutomorphicComparison (GLv)
open AdelicSymplecticBasics (Pl Fv)
section defs
variable {K : Type} [Field K] [NumberField K] {j k : ℕ} {v : Pl K}
def nrm (l : Fin j → Fv K v) (a : Fin j → (Fv K v)ˣ) : X (Fv K v) j := mk (diagonal l) (fun i => a i) 1
abbrev hK (v : Pl K) (j : ℕ) : Measure (GLv (Fin j) v) := SymplecticTransfer.normalizedHaar _ (SymplecticTransfer.IntegralGLSubgroup v (Fin j))
def IsStandardSupportPoint (L Z Z' : Fin j → ℝ) (p : X (Fv K v) j) (z : (Fin j → (Fv K v)ˣ) × (Fin j → (Fv K v)ˣ)) : Prop :=
  ∃ x ∈ SymplecticTransfer.IntegralGLSubgroup v (Fin j), ∃ l : Fin j → Fv K v, (∀ i, ‖l i‖ = L i ∧ ‖(z.1 i).val‖ = Z i ∧ ‖(z.2 i).val‖ = Z' i) ∧
    p = act x (mk (diagonal l) (fun i => z.1 i) fun i => z.2 i)
def std (ρ : (Fv K v)ˣ →* ℂˣ) (L Z Z' : Fin j → ℝ) (p : X (Fv K v) j) : ℂ :=
  if h : ∃ z, IsStandardSupportPoint L Z Z' p z then ∏ i, (ρ (h.choose.1 i * h.choose.2 i) : ℂ) else 0
def Val (v : Pl K) (Z : Fin j → ℝ) : Prop := ∀ i, ∃ x : (Fv K v)ˣ, ‖x.val‖ = Z i
def Inv (g : X (Fv K v) j → ℂ) : Prop := ∀ p, g p ≠ 0 → (mt p).det ≠ 0
end defs
def Rel {K : Type} [Field K] [NumberField K] {j : ℕ} {v : Pl K} (ε : ℝ) (l : Fin (j + 1) → Fv K v) (a : Fin (j + 1) → (Fv K v)ˣ)
    (d e : (Fv K v)ˣ) (l' : Fin j → Fv K v) (a' : Fin j → (Fv K v)ˣ) : Prop := (∃ x, act x (nrm l a) = yd d e (nrm l' a')) ∧
  (∀ i, ‖(a' i * a i.castSucc / d ^ 2).val - 1‖ ≤ ε) ∧ ‖(e / a (Fin.last j)).val - 1‖ ≤ ε ∧ ‖d.val‖ = ‖l 0 * (a 0).val‖
end CyclicBaseChange.E
end
end
section
open NumberField Matrix MeasureTheory Filter Topology
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace CyclicBaseChange.E.MonomialDataInduction
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk WBC
open AutomorphicComparison (GLv)
open AdelicSymplecticBasics (Pl Fv)
variable {K : Type} [Field K] [NumberField K] {j : ℕ} {v : Pl K}
theorem rw_mk {A : Type} [CommRing A] (g : Matrix (Fin j) (Fin j) A) (x y) : rw (mk g x y) = x := rfl
theorem cl_mk {A : Type} [CommRing A] (g : Matrix (Fin j) (Fin j) A) (x y) : cl (mk g x y) = y := rfl
end CyclicBaseChange.E.MonomialDataInduction
end
end
