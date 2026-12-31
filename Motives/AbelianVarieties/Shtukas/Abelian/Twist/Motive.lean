import Motives.AbelianVarieties.Shtukas.Abelian.Twist.Defs

noncomputable section
namespace ShtukaTheory.Abelian.Twist
open Matrix Polynomial Filter Topology
open scoped Kronecker

set_option linter.unusedSectionVars false

variable {ι ι' κ δ : Type} [Fintype ι] [Fintype ι'] [Fintype κ] [Fintype δ] [DecidableEq ι] [DecidableEq ι']
  [DecidableEq κ] [DecidableEq δ] {ℓ : ℕ} [Fact ℓ.Prime]

theorem map_smul_eq {R R' : Type} [CommRing R] [CommRing R'] (f : R →+* R') (c : R) (A : Matrix ι κ R) :
    (c • A).map f = f c • A.map f := by ext; simp

theorem exists_components {K L : Type} [Field K] [Field L] (j : K →+* L) (u : Matrix ι κ L) :
    ∃ (α : Type) (s : Finset α) (c : α → L) (w : α → Matrix ι κ K), u = ∑ a ∈ s, c a • (w a).map j ∧
      ∀ (A : Matrix ι ι K) (B : Matrix κ κ K), A.map j * u = u * B.map j → ∀ a, A * w a = w a * B := by
  classical
  let := j.toAlgebra
  let b := Module.Free.chooseBasis K L
  refine ⟨_, Finset.univ.biUnion fun x : ι × κ => (b.repr (u x.1 x.2)).support, b, fun a => u.map (b.coord a), ?_,
    fun A B h a => ?_⟩
  · ext x y
    conv_lhs => rw [← b.linearCombination_repr (u x y), Finsupp.linearCombination_apply]
    rw [Finsupp.sum_of_support_subset _ (Finset.subset_biUnion_of_mem
      (fun x : ι × κ => (b.repr (u x.1 x.2)).support) (Finset.mem_univ (x, y))) _ (by simp), Matrix.sum_apply]
    exact Finset.sum_congr rfl fun a _ => mul_comm (j _) _
  · ext x y
    have e (c : K) (z : L) : j c * z = c • z := rfl
    have := congrArg (b.coord a) (congrFun₂ h x y)
    simp only [mul_apply, map_apply, mul_comm (u _ _), e, map_sum, map_smul, smul_eq_mul] at this ⊢
    simpa only [mul_comm] using this

variable (M : Hodge ℓ) {μ : Matrix ι ι ℂ} {μ' : Matrix ι' ι' ℂ} {ρ : GalQ → Matrix ι ι ℚ_[ℓ]}
  {ρ' : GalQ → Matrix ι' ι' ℚ_[ℓ]}

variable {j : ℚ_[ℓ] →+* ℂ} {β : GalQ → Matrix κ κ ℂ} {ϑ : GalQ → ℂ} {i : Matrix ι κ ℂ} {q : Matrix κ ι ℂ}
  {i' : Matrix ι' Unit ℂ} {q' : Matrix Unit ι' ℂ} {w : ℤ}

end ShtukaTheory.Abelian.Twist
