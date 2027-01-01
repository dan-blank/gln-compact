import GaussianModel.FormsAsCovers.Sheaf.Pigeonhole.Defs

noncomputable section

namespace FormsAsCovers.Sheaf.Pigeon

open GaussianFoundations.Laurent QuaternionForms Polynomial Filter Topology

variable {A A' B β I : Type} [OpField A] [OpField A'] [Ring B] [Fintype β] {R Z z₀ : ℕ} {ε ε' η η' r : ℝ} {T : Bool → Finset ℕ}

structure Near (φ : B →+* A) (R Z : ℕ) (ε η : ℝ) (T : Bool → Finset ℕ) (z₀ : ℕ) (d : β → B[X]) (Λ : Bool → B) (σ : Bool → B[X]) : Prop where
  index : Disjoint (T true) (T false) ∧ (∀ b, T b ⊆ .Icc 1 R) ∧ z₀ < Z
  root (b) : ‖φ ((∏ t ∈ T b, (X - (t : ℤ[X]))).aeval (Λ b))‖ ≤ η
  comm (b i k) : ‖φ (Λ b * (d i).coeff k - (d i).coeff k * Λ b)‖ ≤ η
  onto (b) : 1 - ε - ‖φ ((σ b).eval (z₀ : B))‖ ≤ η
  rank (z : Fin Z) : Mx.rk (.of fun b (i : Option β) => φ ((i.elim 1 d).eval (Λ b * z.1) * (σ b).eval (z.1 : B))) - (1 + ε) ≤ η

variable {φ : B →+* A} {d : β → B[X]} {Λ : Bool → B} {σ : Bool → B[X]}

theorem Near.mono (h : Near φ R Z ε η T z₀ d Λ σ) (l : η ≤ η') : Near φ R Z ε η' T z₀ d Λ σ :=
  ⟨h.index, fun b => (h.root b).trans l, fun b i k => (h.comm b i k).trans l, fun b => (h.onto b).trans l, fun z => (h.rank z).trans l⟩

theorem near_map : Near (.id A) R Z ε η T z₀ (fun i => (d i).map φ) (φ <| Λ ·) (fun b => (σ b).map φ) ↔ Near φ R Z ε η T z₀ d Λ σ := by
  have a b (p : ℤ[X]) : p.aeval (φ (Λ b)) = φ (p.aeval (Λ b)) := aeval_algHom_apply φ.toIntAlgHom ..
  have e b (z : ℕ) (i : Option β) : (i.elim 1 fun i => (d i).map φ).eval (φ (Λ b) * z) = φ ((i.elim 1 d).eval (Λ b * z)) := by
    rw [← map_natCast φ, ← map_mul]; cases i <;> simp [-map_mul]
  constructor <;> refine fun ⟨i, p, q, r, s⟩ => ⟨i, ?_, ?_, ?_, ?_⟩ <;>
    simp only [a, e, RingHom.id_apply, coeff_map, eval_natCast_map, map_mul, map_sub] at p q r s ⊢ <;> assumption

section
variable {d : β → A[X]} {Λ : Bool → A} {σ σ' : Bool → A[X]}

theorem Near.map (h : Near (.id A) R Z ε η T z₀ d Λ σ) (φ : A →+* A') : Near (.id A') R Z ε η T z₀ (fun i => (d i).map φ) (φ <| Λ ·) fun b => (σ b).map φ :=
  near_map.2 ⟨h.index, fun b => (rank_ringHom φ _).trans_le (h.root b), fun b i k => (rank_ringHom φ _).trans_le (h.comm b i k),
    fun b => by rw [rank_ringHom]; exact h.onto b, fun z => le_trans (sub_le_sub_right (Mx.rk_map_le φ (.of _)) _) (h.rank z)⟩

end

variable [Algebra ℚ A] {a b : A}

end FormsAsCovers.Sheaf.Pigeon
