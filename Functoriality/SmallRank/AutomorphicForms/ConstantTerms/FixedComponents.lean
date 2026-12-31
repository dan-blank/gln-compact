import Functoriality.SmallRank.AutomorphicForms.ConstantTerms.PureTensors
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
open scoped TensorProduct
set_option linter.unusedSectionVars false
noncomputable section
namespace SymplecticTransfer
open AdelicSymplecticBasics
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F] {S0 : Finset (Pl F)} {n : ℕ} {b0 : ℝ}
section contr
variable {ι : Type} [Fintype ι] [DecidableEq ι] {Y : ι → Type} [∀ i, AddCommGroup (Y i)]
  [∀ i, Module ℂ (Y i)]
def contrM (lam : ∀ j, Y j →ₗ[ℂ] ℂ) (i : ι) : MultilinearMap ℂ Y (Y i) :=
  MultilinearMap.mk' (fun y => (∏ j ∈ Finset.univ.erase i, lam j (y j)) • y i)
    (fun y j a b => by
      by_cases h : j = i
      · subst h
        have : ∀ c, ∏ l ∈ Finset.univ.erase j, lam l (Function.update y j c l) =
            ∏ l ∈ Finset.univ.erase j, lam l (y l) := fun c => Finset.prod_congr rfl fun l hl => by
          rw [Function.update_of_ne (Finset.ne_of_mem_erase hl)]
        simp only [this, Function.update_self, smul_add]
      · have hj : j ∈ Finset.univ.erase i := Finset.mem_erase.2 ⟨h, Finset.mem_univ _⟩
        have : ∀ c, ∏ l ∈ Finset.univ.erase i, lam l (Function.update y j c l) =
            lam j c * ∏ l ∈ (Finset.univ.erase i).erase j, lam l (y l) := fun c => by
          rw [← Finset.mul_prod_erase _ _ hj, Function.update_self]
          congr 1
          exact Finset.prod_congr rfl fun l hl => by
            rw [Function.update_of_ne (Finset.ne_of_mem_erase hl)]
        simp only [this, Function.update_of_ne (Ne.symm h), map_add, add_mul, add_smul])
    (fun y j c a => by
      by_cases h : j = i
      · subst h
        have : ∀ c, ∏ l ∈ Finset.univ.erase j, lam l (Function.update y j c l) =
            ∏ l ∈ Finset.univ.erase j, lam l (y l) := fun c => Finset.prod_congr rfl fun l hl => by
          rw [Function.update_of_ne (Finset.ne_of_mem_erase hl)]
        simp only [this, Function.update_self]
        rw [smul_comm]
      · have hj : j ∈ Finset.univ.erase i := Finset.mem_erase.2 ⟨h, Finset.mem_univ _⟩
        have : ∀ c, ∏ l ∈ Finset.univ.erase i, lam l (Function.update y j c l) =
            lam j c * ∏ l ∈ (Finset.univ.erase i).erase j, lam l (y l) := fun c => by
          rw [← Finset.mul_prod_erase _ _ hj, Function.update_self]
          congr 1
          exact Finset.prod_congr rfl fun l hl => by
            rw [Function.update_of_ne (Finset.ne_of_mem_erase hl)]
        simp only [this, Function.update_of_ne (Ne.symm h), map_smul, smul_eq_mul, mul_assoc, mul_smul])
theorem contrM_apply (lam : ∀ j, Y j →ₗ[ℂ] ℂ) (i : ι) (y) :
    contrM lam i y = (∏ j ∈ Finset.univ.erase i, lam j (y j)) • y i := rfl
theorem contr_map (lam : ∀ j, Y j →ₗ[ℂ] ℂ) (i : ι) (g : ∀ j, Y j →ₗ[ℂ] Y j)
    (hg : ∀ j ≠ i, g j = LinearMap.id) (x : ⨂[ℂ] j, Y j) :
    PiTensorProduct.lift (contrM lam i) (PiTensorProduct.map g x) =
      g i (PiTensorProduct.lift (contrM lam i) x) := by
  induction x using PiTensorProduct.induction_on with
  | smul_tprod c y =>
    simp only [map_smul, PiTensorProduct.map_tprod, PiTensorProduct.lift.tprod, contrM_apply]
    congr 2
    exact Finset.prod_congr rfl fun l hl => by rw [hg l (Finset.ne_of_mem_erase hl)]; rfl
  | add x y a b => simp only [map_add, a, b]
theorem exists_contr {x : ⨂[ℂ] j, Y j} (hx : x ≠ 0) (i : ι) :
    ∃ lam, PiTensorProduct.lift (contrM lam i) x ≠ 0 := by
  let b := fun j => Module.Basis.ofVectorSpace ℂ (Y j)
  obtain ⟨p, hp⟩ : ∃ p, (Basis.piTensorProduct b).repr x p ≠ 0 := by
    by_contra h
    push Not at h
    exact hx ((Basis.piTensorProduct b).repr.injective (by ext p; simp [h p]))
  refine ⟨fun j => (b j).coord (p j), fun h => hp ?_⟩
  have : ∀ x, (Basis.piTensorProduct b).repr x p =
      (b i).coord (p i) (PiTensorProduct.lift (contrM (fun j => (b j).coord (p j)) i) x) := fun x => by
    induction x using PiTensorProduct.induction_on with
    | smul_tprod c y =>
      simp only [map_smul, PiTensorProduct.lift.tprod, contrM_apply, Finsupp.smul_apply,
        Basis.piTensorProduct_repr_tprod_apply, smul_eq_mul, Module.Basis.coord_apply]
      rw [Finset.prod_erase_mul _ _ (Finset.mem_univ i)]
    | add x y a b => simp only [map_add, Finsupp.add_apply, a, b]
  rw [this, h, map_zero]
end contr
end SymplecticTransfer
