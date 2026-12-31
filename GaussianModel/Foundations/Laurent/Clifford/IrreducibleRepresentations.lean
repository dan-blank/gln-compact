import GaussianModel.Foundations.Laurent.Clifford.Defs
import GaussianModel.Foundations.CompactLieGroups.Defs

namespace GaussianFoundations.Laurent.Irrep
open Matrix Topology
variable {G : Type} [Group G] [TopologicalSpace G]

instance instInhabited : Inhabited (Irrep G) :=
  ⟨1, 1, continuous_const, by simp, one_pos, fun A _ => ⟨A 0 0, by ext p q; simp [Subsingleton.elim p 0, Subsingleton.elim q 0]⟩⟩

variable {m : Type} [Fintype m] [DecidableEq m]

theorem exists_block {A : Matrix m m ℂ} (h : A.IsHermitian) (n : ∀ c : ℂ, A ≠ c • 1) {v : m → ℂ} (z : v ≠ 0) :
    ∃ (s : Finset m) (T : Matrix s m ℂ), s ≠ .univ ∧ T * Tᴴ = 1 ∧ T *ᵥ v ≠ 0 ∧ ∀ B, Commute A B → T * B * Tᴴ * T = T * B := by
  obtain ⟨U, d, u, u', e⟩ : ∃ (U : Matrix m m ℂ) (d : m → ℂ), U * Uᴴ = 1 ∧ Uᴴ * U = 1 ∧ U * A * Uᴴ = diagonal d :=
    ⟨star h.eigenvectorUnitary, _, by simp [← star_eq_conjTranspose], by simp [← star_eq_conjTranspose],
      by simpa [← star_eq_conjTranspose] using h.conjStarAlgAut_star_eigenvectorUnitary⟩
  have c (B : Matrix m m ℂ) : B * Uᴴ * U = B := by rw [mul_assoc, u', mul_one]
  obtain ⟨i, k⟩ := Function.ne_iff.1 (show U *ᵥ v ≠ 0 from fun k => z (by simpa [u'] using congrArg (Uᴴ *ᵥ ·) k))
  let s : Finset m := {p | d p = d i}
  refine ⟨s, U.submatrix (↑) id, fun a => n (d i) ?_, ?_, Function.ne_iff.2 ⟨⟨i, by simp [s]⟩, k⟩, fun B b => ?_⟩
  · rw [show d = fun _ => d i by simpa [s, funext_iff] using a, ← smul_one_eq_diagonal] at e
    simpa [← mul_assoc, u', c] using congrArg (Uᴴ * · * U) e
  · exact (congrArg (submatrix · Subtype.val Subtype.val) u).trans (submatrix_one _ Subtype.val_injective)
  · have : diagonal d * (U * B * Uᴴ) = U * B * Uᴴ * diagonal d := by simp only [← e, ← mul_assoc, c, b.right_comm]
    ext p q
    refine (s.sum_coe_sort fun r => (U * B * Uᴴ) p r * U r q).trans (.trans (Finset.sum_filter_of_ne fun r _ n => ?_) congr($(c (U * B)) p q))
    have := congr($this p r)
    rw [diagonal_mul, mul_diagonal, (Finset.mem_filter.1 p.2).2, mul_comm] at this
    exact (mul_left_cancel₀ (left_ne_zero_of_mul n) this).symm

theorem exists_quotient (σ : G →* Matrix m m ℂ) (c : Continuous σ) (u : ∀ g, star (σ g) = σ g⁻¹) {v : m → ℂ} (z : v ≠ 0) :
    ∃ (ρ : Irrep G) (T : Matrix (Fin ρ.dim) m ℂ), (∀ g, T * σ g = ρ.hom g * T) ∧ T *ᵥ v ≠ 0 := by
  induction e : Fintype.card m using Nat.strong_induction_on generalizing m with | _ n ih
  by_cases! h : ∀ A : Matrix m m ℂ, A.IsHermitian → (∀ g, Commute A (σ g)) → ∃ c : ℂ, A = c • 1
  · let f := Fintype.equivFin m
    obtain ⟨i, k⟩ := Function.ne_iff.1 z
    refine ⟨⟨_, (reindexAlgEquiv ℂ ℂ f).toMonoidHom.comp σ, c.matrix_reindex f f, fun g => congrArg (reindex f f) (u g), Fintype.card_pos_iff.2 ⟨i⟩,
      fun A a => ?_⟩, f.symm.toPEquiv.toMatrix, fun g => by ext; simp [PEquiv.toMatrix_toPEquiv_mul, PEquiv.mul_toMatrix_toPEquiv],
      Function.ne_iff.2 ⟨f i, by simpa [PEquiv.toMatrix_toPEquiv_mulVec] using k⟩⟩
    obtain ⟨A, rfl⟩ := (reindexAlgEquiv ℂ ℂ f).surjective A
    have a (g) : Commute A (σ g) := .of_map (reindexAlgEquiv ℂ ℂ f).injective (a g)
    have b (g) : Commute (star A) (σ g) := by simpa [u] using (a g⁻¹).star_star
    obtain ⟨x, hx⟩ := h (realPart A) (realPart A).2 fun g => realPart_apply_coe A ▸ ((a g).add_left (b g)).smul_left _
    obtain ⟨y, hy⟩ := h (imaginaryPart A) (imaginaryPart A).2 fun g => imaginaryPart_apply_coe A ▸ (((a g).sub_left (b g)).smul_left _).smul_left _
    exact ⟨x + .I * y, by rw [← realPart_add_I_smul_imaginaryPart A, hx, hy, smul_smul, ← add_smul, _root_.map_smul, _root_.map_one]⟩
  obtain ⟨A, h, a, k⟩ := h
  obtain ⟨s, T, p, t, z, b⟩ := exists_block h k z
  let π : G →* Matrix s s ℂ := ⟨⟨fun g => T * σ g * Tᴴ, by simp [t]⟩, fun g _ => by simp only [← Matrix.mul_assoc, b _ (a g), _root_.map_mul]⟩
  obtain ⟨ρ, S, i, z⟩ := ih _ (by rwa [← e, Fintype.card_coe, Finset.card_lt_iff_ne_univ]) π ((continuous_const.matrix_mul c).matrix_mul continuous_const)
    (fun g => by simp [π, ← u, star_eq_conjTranspose, Matrix.mul_assoc]) z rfl
  exact ⟨ρ, S * T, fun g => by rw [Matrix.mul_assoc, ← b _ (a g), ← Matrix.mul_assoc, ← Matrix.mul_assoc _ S, ← i]; rfl, by simpa using z⟩

theorem eq_zero (σ : G →* Matrix m m ℂ) (c : Continuous σ) (u : ∀ g, star (σ g) = σ g⁻¹) {A : Matrix m m ℂ}
    (h : ∀ (ρ : Irrep G) (T : Matrix (Fin ρ.dim) m ℂ), (∀ g, T * σ g = ρ.hom g * T) → T * A = 0) : A = 0 := ext_iff_mulVec.2 fun v => by
  by_contra z
  obtain ⟨ρ, T, i, z⟩ := exists_quotient σ c u (v := A *ᵥ v) (by simpa using z)
  simp [h ρ T i] at z

variable [IsTopologicalGroup G] [CompactSpace G]

theorem eq_one [T2Space G] {g : G} (h : ∀ ρ : Irrep G, ρ.hom g = 1) : g = 1 := by
  by_contra n
  obtain ⟨_, σ, c, u, k⟩ := Galois.exists_rep (compl_singleton_mem_nhds (Ne.symm n))
  exact k g (sub_eq_zero.1 (eq_zero σ c u fun ρ T i => by simp [Matrix.mul_sub, i, h])) rfl

end GaussianFoundations.Laurent.Irrep
