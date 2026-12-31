import Functoriality.SmallRank.PadicGroups.GenericIrreducibility.DensityAndComplements
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
open scoped Pointwise NNReal TensorProduct
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace SymplecticTransfer.GenericIrreducibility
open AdelicSymplecticBasics G1 G4
variable {F : Type} [Field F] [NumberField F] {n : ℕ} {v : Pl F} {𝔣 : Fam n v}
theorem schur {ι : Type} [Fintype ι] [DecidableEq ι] (δ : SqInt v ι) (ha : Admis δ.π)
    (T : Module.End ℂ δ.V) (hT : ∀ h x, T (δ.π h x) = δ.π h (T x)) : ∃ c : ℂ, ∀ x, T x = c • x := by
  have := δ.irr.1
  obtain ⟨x₁, hx₁⟩ := exists_ne (0 : δ.V)
  let J := (MulAction.stabilizer (Module.End ℂ _)ˣ x₁).comap δ.π.asGroupHom
  have := LB.fd_adm ha (J := J) (ha.1 x₁)
  have : Nontrivial (LB.fx δ.π J) := ⟨⟨x₁, fun _ h => h⟩, 0, fun h => hx₁ (congrArg Subtype.val h)⟩
  have hm : ∀ x ∈ LB.fx δ.π J, T x ∈ LB.fx δ.π J := fun x hx j hj => by rw [← hT, hx j hj]
  obtain ⟨χ, hχ⟩ := Module.End.exists_eigenvalue (T.restrict hm)
  obtain ⟨⟨x₀, _⟩, hx⟩ := hχ.exists_hasEigenvector
  have e : T x₀ = χ • x₀ := congrArg Subtype.val hx.apply_eq_smul
  have h0 : x₀ ≠ 0 := fun h => hx.2 (Subtype.ext h)
  refine ⟨χ, fun x => ?_⟩
  have := (δ.irr.2 (Module.End.eigenspace T χ) fun h ξ hξ => by
    rw [Module.End.mem_eigenspace_iff] at hξ ⊢
    rw [hT, hξ, map_smul]).resolve_left fun h =>
      h0 ((Submodule.eq_bot_iff _).1 h x₀ (Module.End.mem_eigenspace_iff.2 e))
  exact Module.End.mem_eigenspace_iff.1 (this ▸ Submodule.mem_top)
theorem loc (y : 𝔣.Y) : ∃ S : ∀ i, Finset (𝔣.δ i).V, ∀ A B : ∀ i, Module.End ℂ (𝔣.δ i).V,
    (∀ i, ∀ x ∈ S i, A i x = B i x) → PiTensorProduct.map A y = PiTensorProduct.map B y := by
  classical
  induction y using PiTensorProduct.induction_on with
  | smul_tprod c x =>
    refine ⟨fun i => {x i}, fun A B h => ?_⟩
    simp only [map_smul, PiTensorProduct.map_tprod]
    congr 2; funext i; exact h i _ (by simp)
  | add x y hx hy =>
    obtain ⟨S, hS⟩ := hx
    obtain ⟨S', hS'⟩ := hy
    refine ⟨fun i => S i ∪ S' i, fun A B h => ?_⟩
    rw [map_add, map_add, hS A B fun i x hx => h i x (by simp [hx]), hS' A B fun i x hx => h i x (by simp [hx])]
theorem map_smulRight_inner_eq_smul_tprod (x₀ x : ∀ i, (𝔣.δ i).V) (y : 𝔣.Y) :
    PiTensorProduct.map (fun i => ((𝔣.δ i).ip (x₀ i)).smulRight (x i)) y =
      𝔣.cof x₀ y • PiTensorProduct.tprod ℂ x := by
  induction y using PiTensorProduct.induction_on with
  | smul_tprod c y => simp [G1.cof_tprod, MultilinearMap.map_smul_univ, smul_smul]
  | add x y hx hy => rw [map_add, map_add, hx, hy, add_smul]
theorem map_sum {κ : Fin 𝔣.β.r → Type} (s : ∀ i, Finset (κ i)) (A : ∀ i, κ i → Module.End ℂ (𝔣.δ i).V) (y : 𝔣.Y) :
    PiTensorProduct.map (fun i => ∑ a ∈ s i, A i a) y =
      ∑ a ∈ Fintype.piFinset s, PiTensorProduct.map (fun i => A i (a i)) y := by
  have := (PiTensorProduct.mapMultilinear ℂ (fun i => (𝔣.δ i).V) fun i => (𝔣.δ i).V).map_sum_finset A s
  simp only [PiTensorProduct.mapMultilinear_apply] at this
  rw [this, LinearMap.sum_apply]
theorem map_smul' (c : Fin 𝔣.β.r → ℂ) (A : ∀ i, Module.End ℂ (𝔣.δ i).V) (y : 𝔣.Y) :
    PiTensorProduct.map (fun i => c i • A i) y = (∏ i, c i) • PiTensorProduct.map A y := by
  have := (PiTensorProduct.mapMultilinear ℂ (fun i => (𝔣.δ i).V) fun i => (𝔣.δ i).V).map_smul_univ c A
  simp only [PiTensorProduct.mapMultilinear_apply] at this
  rw [this, LinearMap.smul_apply]
end SymplecticTransfer.GenericIrreducibility
