import Functoriality.SmallRank.Statements.SymplecticTransfer.PrimitiveLocalStatements
import Functoriality.SmallRank.PadicGroups.LocalSections.FlatSections
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
set_option linter.unusedSectionVars false
noncomputable section
namespace SymplecticTransfer.G4
open AdelicSymplecticBasics
variable {F : Type} [Field F] [NumberField F] {n : ℕ} {v : Pl F} (𝔣 : Fam n v)
abbrev LL := ∀ i, GL (𝔣.β.B i) (Fv F v)
def dl : Representation ℂ (LL 𝔣) 𝔣.Y where
  toFun b := PiTensorProduct.map fun i => (𝔣.δ i).π (b i)
  map_one' := by simp only [Pi.one_apply, map_one]; exact PiTensorProduct.map_one
  map_mul' a b := by simp only [Pi.mul_apply, map_mul]; exact PiTensorProduct.map_mul _ _
theorem tensorRep_apply₂ (b : LL 𝔣) : dl 𝔣 b = PiTensorProduct.map fun i => (𝔣.δ i).π (b i) := rfl
def tB (μ : Fin n → ℤ) : LL 𝔣 := fun i =>
  ⟨diagonal fun a => (unif v ^ μ a.1).val, diagonal fun a => ((unif v ^ μ a.1)⁻¹).val,
    by simp only [diagonal_mul_diagonal, Units.mul_inv, diagonal_one],
    by simp only [diagonal_mul_diagonal, Units.inv_mul, diagonal_one]⟩
theorem dl_tprod_eq_tprod_apply (b : LL 𝔣) (x) : dl 𝔣 b (PiTensorProduct.tprod ℂ x) =
    PiTensorProduct.tprod ℂ fun i => (𝔣.δ i).π (b i) (x i) := PiTensorProduct.map_tprod _ _
theorem tensorRep_eventually_fixes (w : 𝔣.Y) : ∀ᶠ b in 𝓝 (1 : LL 𝔣), dl 𝔣 b w = w := by
  induction w using PiTensorProduct.induction_on with
  | smul_tprod r x =>
    have : ∀ᶠ b in 𝓝 (1 : LL 𝔣), ∀ i, (𝔣.δ i).π (b i) (x i) = x i := eventually_all.2 fun i =>
      ((continuous_apply i).tendsto' (1 : LL 𝔣) 1 rfl).eventually (p := fun g => (𝔣.δ i).π g (x i) = x i)
        (((𝔣.δ i).smooth (x i)).mem_nhds (by simp))
    exact this.mono fun b hb => by rw [map_smul, dl_tprod_eq_tprod_apply]; simp only [hb]
  | add a b ha hb => filter_upwards [ha, hb] with g h h'; rw [map_add, h, h']
theorem aeval_inter {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    (A : V →ₗ[ℂ] W) {T : Module.End ℂ V} {T' : Module.End ℂ W} (h : ∀ x, T' (A x) = A (T x))
    (p : Polynomial ℂ) (x : V) : Polynomial.aeval T' p (A x) = A (Polynomial.aeval T p x) := by
  induction p using Polynomial.induction_on generalizing x with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | monomial k a ih =>
    rw [pow_succ, ← mul_assoc, map_mul, map_mul (Polynomial.aeval T), Polynomial.aeval_X,
      Polynomial.aeval_X, Module.End.mul_apply, Module.End.mul_apply, h, ih]
theorem tensorRep_mulSingle_tprod_update (i) (g) (x) (y : (𝔣.δ i).V) :
    dl 𝔣 (Pi.mulSingle i g) (PiTensorProduct.tprod ℂ (Function.update x i y)) =
      PiTensorProduct.tprod ℂ (Function.update x i ((𝔣.δ i).π g y)) := by
  rw [dl_tprod_eq_tprod_apply]; congr 1; funext j
  by_cases h : j = i
  · subst h; simp
  · simp [h]
end SymplecticTransfer.G4
