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

theorem Near.move (h : Near (.id A) R Z ε η T z₀ d Λ σ) {τ y : A} (u : 1 - ‖τ‖ ≤ r) (v : ‖y‖ ≤ r) (k : ∀ b j, y ∣ (σ b).coeff j * τ - (σ' b).coeff j)
    (l : ε + 2 * ((Fintype.card β + 1) * r) ≤ ε') : Near (.id A) R Z ε' η T z₀ d Λ σ' := by
  have near b (z : ℕ) : ‖(σ b).eval (z : A) * τ - (σ' b).eval (z : A)‖ ≤ ‖y‖ := by
    rw [← eval_mul_C_of_commute (Nat.cast_commute z τ).symm, ← eval_sub, eval_eq_sum_range]
    obtain ⟨c, e⟩ : y ∣ _ := Finset.dvd_sum fun j (_ : j ∈ Finset.range ((σ b * C τ - σ' b).natDegree + 1)) => (k b j).mul_right ((z : A) ^ j)
    simpa [e] using rank_mul_le_left y c
  refine ⟨h.index, h.root, h.comm, fun b => ?_, fun z => ?_⟩
  · have := h.onto b
    simp only [RingHom.id_apply] at this ⊢
    linarith [(norm_sub_norm_le ..).trans (near b z₀), rank_sylvester ((σ b).eval (z₀ : A)) τ, mul_nonneg (Fintype.card β).cast_nonneg ((norm_nonneg y).trans v)]
  let M (σ : Bool → A[X]) : Matrix Bool (Option β) A := .of fun b i => (i.elim 1 d).eval (Λ b * z.1) * (σ b).eval (z.1 : A)
  classical
  let D : Matrix (Option β) (Option β) A := .diagonal fun _ => τ
  have a : Mx.rk (M σ' - M σ * D) ≤ 2 * ((Fintype.card β + 1) * r) := (Mx.rk_le_sum _).trans <|
    (Finset.sum_le_sum fun b _ => Finset.sum_le_sum (g := fun _ => r) fun i _ => by
      simpa [M, D, mul_assoc, mul_sub] using (rank_mul_le_right ((i.elim 1 d).eval (Λ b * z.1)) _).trans ((norm_sub_rev ..).trans_le ((near b z).trans v))).trans (by simp)
  have b := Mx.rk_add_le (M σ' - M σ * D) (M σ * D)
  have c : Mx.rk (M σ) - _ ≤ _ := h.rank z
  rw [sub_add_cancel] at b
  show Mx.rk (M σ') - _ ≤ _
  linarith [Mx.rk_mul_le_left (M σ) D]
end

variable [Algebra ℚ A] {a b : A}

end FormsAsCovers.Sheaf.Pigeon
