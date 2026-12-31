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

theorem map_ratCast_eq {R R' : Type} [Field R] [Field R'] (f : R →+* R') (A : Matrix ι κ ℚ) :
    (A.map ((↑) : ℚ → R)).map f = A.map (↑) := by ext; simp

theorem hodgeEnd_map {R R' : Type} [Field R] [Field R'] (f : R →+* R') {μ : Matrix ι ι ℂ} {u} (h : u ∈ hodgeEnd R μ) :
    u.map f ∈ hodgeEnd R' μ := by
  induction h using Submodule.span_induction with
  | mem y h => obtain ⟨a, c, rfl⟩ := h; exact Submodule.subset_span ⟨a, c, map_ratCast_eq f a⟩
  | zero => simp
  | add x y _ _ a b => rw [Matrix.map_add _ (map_add f)]; exact add_mem a b
  | smul c y _ a => rw [map_smul_eq]; exact Submodule.smul_mem _ _ a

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

structure Twisted (j : ℚ_[ℓ] →+* ℂ) (ρ : GalQ → Matrix ι ι ℚ_[ℓ]) (μ' : Matrix ι' ι' ℂ) (ρ' : GalQ → Matrix ι' ι' ℚ_[ℓ])
    (β : GalQ → Matrix κ κ ℂ) (ϑ : GalQ → ℂ) (i : Matrix ι κ ℂ) (q : Matrix κ ι ℂ) (i' : Matrix ι' Unit ℂ)
    (q' : Matrix Unit ι' ℂ) : Prop where
  left : ∀ᶠ σ in 𝓝 1, Summand ((ρ σ).map j) (β σ) i q
  right : ∀ᶠ σ in 𝓝 1, Summand ((ρ' σ).map j) (ϑ σ • 1) i' q'
  hodge : i' * q' ∈ hodgeEnd ℂ μ'
  weil (p₀) : ∃ᶠ σ in 𝓝 1, ∃ p v D D', IsPrimeOver p v ∧ p₀ ≤ p ∧ IsFrob v p σ ∧ IsWeil D p (β σ) ∧ IsWeil D' p (ϑ σ • β σ)

variable {j : ℚ_[ℓ] →+* ℂ} {β : GalQ → Matrix κ κ ℂ} {ϑ : GalQ → ℂ} {i : Matrix ι κ ℂ} {q : Matrix κ ι ℂ}
  {i' : Matrix ι' Unit ℂ} {q' : Matrix Unit ι' ℂ} {w : ℤ}

theorem Twisted.map (h : Twisted j ρ μ' ρ' β ϑ i q i' q') (τ : ℂ →+* ℂ) :
    Twisted (τ.comp j) ρ μ' ρ' (fun σ => (β σ).map τ) (fun σ => τ (ϑ σ)) (i.map τ) (q.map τ) (i'.map τ) (q'.map τ) where
  left := h.left.mono fun _ k => k.map τ
  right := h.right.mono fun _ k => by simpa [map_smul_eq] using k.map τ
  hodge := by simpa only [Matrix.map_mul] using hodgeEnd_map τ h.hodge
  weil p₀ := (h.weil p₀).mono fun σ ⟨p, v, D, D', a, b, c, d, e⟩ =>
    ⟨p, v, D, D', a, b, c, d.map τ, map_smul_eq τ (ϑ σ) (β σ) ▸ e.map τ⟩

end ShtukaTheory.Abelian.Twist
