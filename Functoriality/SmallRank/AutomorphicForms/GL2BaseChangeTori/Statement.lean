import Functoriality.SmallRank.AutomorphicForms.GL2BaseChangeAutomorphy.InductionStatement
import Functoriality.SmallRank.Statements.SimpleTraceFormula.QuotientIntegrals
open NumberField Matrix MeasureTheory Filter Topology
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace CyclicBaseChange.E
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk WBC
open AutomorphicComparison (GLv)
open AdelicSymplecticBasics (Fv)
open LocalHarmonicAnalysis.FlathNumberField (ArchimedeanCompletionProduct AdeleRingProduct φK ideleToAdele adelicMatrixHom₂ jG)
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (χK)
open RankinSelbergTheory (G AdelicRowVector ArchimedeanRowVector μV rv)
section gen
open AdelicSymplecticBasics (Pl)
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
abbrev SquareMatrix₅ (K : Type) (n : ℕ) := Matrix (Fin n) (Fin n) K
abbrev AdelicRowColumn (K : Type) [Field K] [NumberField K] (n : ℕ) := AdelicRowVector K (Fin n ⊕ Fin n)
def AdelicCentraliser (γ : SquareMatrix₅ K n) : Subgroup (G K n) where
  carrier := {x | Commute (adelicMatrixHom₂ x) (γ.map (φK K))}
  mul_mem' {a b} h h' := by simp only [Set.mem_setOf_eq, map_mul] at *; exact h.mul_left h'
  one_mem' := by simp only [Set.mem_setOf_eq, map_one]; exact Commute.one_left _
  inv_mem' {a} h := by
    have e : adelicMatrixHom₂ a⁻¹ = ((jG a)⁻¹).val := by rw [← map_inv]; rfl
    simp only [Set.mem_setOf_eq, e] at *; exact Commute.units_inv_left (u := jG a) h
abbrev RationalCentraliser (γ : SquareMatrix₅ K n) := {a : GL (Fin n) K // Commute a.val γ}
def gL (v : Pl K) (γ : SquareMatrix₅ K n) : SquareMatrix₅ (Fv K v) n := γ.map (algebraMap K (Fv K v))
end gen
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicTensorProduct BaseChangeAndInduction
section fr
variable {k L : Fld} [NumberField k] [NumberField L] {n : ℕ}
abbrev nP (h : k ≤ L) (v : AutomorphicTensorProduct.Pl k) (w : AutomorphicTensorProduct.Pl L) : (Fv L w)ˣ →* (Fv k v)ˣ := LocalCoefficients.BaseChangeRankOne.nmP (ptV k v) (ptV L w) h
structure Fr (h : k ≤ L) (θ : L) (γ : SquareMatrix₅ k n) where
  R : AdelicRowVector k (Fin n) ≃ₜ+ AdeleRingProduct L
  Cc : AdelicRowVector k (Fin n) ≃ₜ+ AdeleRingProduct L
  τ : IdeleGroup₃ L ≃ₜ* AdelicCentraliser γ
  v₀ : Fin n → k
  w₀ : Fin n → k
  reg : Reg (mk γ v₀ w₀)
  R1 : R (rv v₀) = 1
  C1 : Cc (rv w₀) = 1
  Rτ : ∀ x t, R (x ᵥ* adelicMatrixHom₂ (τ t).1) = R x * ideleToAdele t
  Cτ : ∀ y t, Cc (adelicMatrixHom₂ (τ t).1 *ᵥ y) = Cc y * ideleToAdele t
  Rγ : ∀ x, R (x ᵥ* γ.map (φK k)) = R x * φK L θ
  RowColumnMapSmul : ∀ (c : k) x, R (φK k c • x) = φK L (incl h c) * R x ∧ Cc (φK k c • x) = φK L (incl h c) * Cc x
  pair : ∀ x y, χK k (x ⬝ᵥ y) = χK L (R x * Cc y)
  mp : MeasurePreserving (fun p : AdelicRowColumn k n => (![R (p ∘ .inl), Cc (p ∘ .inr)] : V2 L)) (μV k _) (μV L _)
  det : ∀ t, adelicDet (τ t).1 = (letI := (incl h).toAlgebra; nmI k t)
  rat : ∃ e : Lˣ ≃ RationalCentraliser γ, ∀ a, rationalToAdelicGL₄ k _ (e a).1 = (τ (principalIdele₂ L a)).1
  sch : ∀ Φ : V2 L → ℂ, IsAdelicSchwartzBruhat Φ ↔ IsAdelicSchwartzBruhat fun p : AdelicRowColumn k n => Φ ![R (p ∘ .inl), Cc (p ∘ .inr)]
  RI : ArchimedeanRowVector k (Fin n) ≃L[ℝ] ArchimedeanCompletionProduct L
  CI : ArchimedeanRowVector k (Fin n) ≃L[ℝ] ArchimedeanCompletionProduct L
  inf : ∀ x, (R x).1 = RI (RankinSelbergTheory.inf x) ∧ (Cc x).1 = CI (RankinSelbergTheory.inf x)
  loc : ∀ v x y, cv v x = cv v y ↔ ∀ w ∈ ov h v, ev w (R x).2 = ev w (R y).2
  locC : ∀ v x y, cv v x = cv v y ↔ ∀ w ∈ ov h v, ev w (Cc x).2 = ev w (Cc y).2
  int : ∀ᶠ v in cofinite, ∀ x, (‖cv v x‖ ≤ 1 ↔ ∀ w ∈ ov h v, ‖ev w (R x).2‖ ≤ 1) ∧ (‖cv v x‖ ≤ 1 ↔ ∀ w ∈ ov h v, ‖ev w (Cc x).2‖ ≤ 1)
  τv : ∀ v, ∀ w ∈ ov h v, ∀ u, ∃ t, (τ (localIdeleEmbedding₂ w u)).1 = finitePlaceEmbeddingGL v t ∧ GeneralLinearGroup.det t = nP h v w u
  spl : ∀ v, SplSep (gL v γ) ↔ SplitIn h v
  existsLocalDiagonalisation : ∀ v (e : Fin n ≃ ov h v) (θ' : Lˣ), (θ' : L) = θ → ∃ (y : GLv (Fin n) v) (ρ : Fin n → (Fv k v)ˣ), ∀ a : IdeleGroup₃ L,
    act y (mk (gL v γ) (cv v (R.symm (ideleToAdele a))) (cv v (rv w₀))) =
      mk (diagonal fun i => (nP h v (e i) (Units.map (algebraMap L (Fv L (e i).1)).toMonoidHom θ')).val)
        (fun i => (nP h v (e i) (Units.map (ev (e i).1).toMonoidHom a.2) * ρ i).val) 1
def Fr.pull {h : k ≤ L} {θ : L} {γ : SquareMatrix₅ k n} (F : Fr h θ γ) (Ψ : AdelicRowColumn k n → ℂ) (p : V2 L) : ℂ :=
  Ψ (Sum.elim (F.R.symm (p 0)) (F.Cc.symm (p 1)))
end fr
end CyclicBaseChange.E
