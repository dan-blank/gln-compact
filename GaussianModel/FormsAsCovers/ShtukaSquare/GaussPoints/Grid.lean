import GaussianModel.FormsAsCovers.ShtukaSquare.GaussPoints.LatticeCrossings

noncomputable section
namespace FormsAsCovers.Blur.Gauss
open Grand Grand.Mirror GaussianFoundations Maass Filter Topology Finset 𝔸 Matrix NumberField Lifting
open Far hiding res
open FormsAsCovers.Blur.Zero (rows wedge IsSimple)

variable {n : ℕ} [HasField n] {p : Nat.Primes} {σ : Type} [Fintype σ] [DecidableEq σ] {τ : Scale} {L : Lin} [World L] {W : AllFields τ L} {𝕜 : Residue W p}

structure Grid (Y Z : Cycle n 𝕜 σ) (β : Set (GL (Fin n) 𝔸)) (M B : ℕ) where
  P : Type
  [fintype : Fintype P]
  dir : P → σ → ZMod p
  slide : P → (σ → Fin B) → σ → ZMod p
  simple : IsSimple M dir
  box (j) : IsSimple B (slide j)
  disjoint : slide.uncurry.Injective
  label : P → (σ → Fin B) → GL (Fin n) 𝔸
  mem (j k) : label j k ∈ β
  cross : P → (σ → Fin B) → Crossing n p
  link (j k) : Link Y.g Z.g (chart Y.red (dir j)) (chart Z.red (slide j k)) (label j k) (cross j k)

attribute [instance] Grid.fintype

theorem eq_zero_of_residue {F : Type} [Field F] [NumberField F] (ρ : 𝓞 F →+* ZMod p) : Ideal.absNorm (RingHom.ker ρ) = p ∧
    ∀ {x : 𝓞 F} {X : ℝ}, ρ x = 0 → (∀ s : F →+* ℂ, ‖s x‖ ≤ X) → X ^ Module.finrank ℚ F < p → x = 0 := by
  have e : Ideal.absNorm (RingHom.ker ρ) = p := (Nat.card_congr (ρ.quotientKerEquivOfSurjective (ZMod.ringHom_surjective ρ)).toEquiv).trans (Nat.card_zmod _)
  exact ⟨e, fun z h l => by
    simpa using Nat.eq_zero_of_dvd_of_lt (e ▸ Int.natCast_dvd.1 (Ideal.absNorm_dvd_norm_of_mem (I := RingHom.ker ρ) z)) (Nat.cast_lt.1 ((Zero.natAbs_norm_le h).trans_lt l))⟩

namespace Coords
variable (E : Coords n (σ ⊕ Unit)) (ρ : 𝓞 (Fld n) →+* ZMod p)

theorem exists_unit {A} (h : A.det = 1) : ∃ B : GL (Fin n) ℚ, B.1 = E.mat A ∧ B.1.det = 1 ∧ re B ∈ linearGL n :=
  ⟨SpecialLinearGroup.toGL ⟨_, E.det_mat h⟩, rfl, E.det_mat h, re_mem (E.commute_mat A)⟩

theorem exists_forms {N : ℕ} (index : ∀ x, ∃ z, E.int z = N • x) (unit : (N : ZMod p) ≠ 0) (has : ∀ a : 𝓞 (Fld n), 𝕜.Has (embeddingInAlgebraicClosure₂ n a) (ρ a))
    {B : Matrix _ _ (𝓞 (Fld n))} (det : B.det = 1) : ∃ r : Option σ → Fin n → ZMod p, (∀ j, r j ∈ linearResidues 𝕜 1) ∧ LinearIndependent (ZMod p) r ∧
      ∀ t v, ρ (wedge t (Pi.single (.inr ()) 1)) ≠ 0 → chart r (Zero.dir ρ t) ⬝ᵥ (v ·) = ρ (wedge t (B *ᵥ E.int v)) / ρ (wedge t (Pi.single (.inr ()) 1)) := by
  obtain ⟨r, m, val⟩ : ∃ r : Option σ → _, (∀ j, r j ∈ linearResidues 𝕜 1) ∧ ∀ j v, r j ⬝ᵥ ((v : Fin n → ℤ) · : _ → ZMod p) = ρ ((B *ᵥ E.int v) (j.elim (.inr ()) .inl)) :=
    ⟨fun j => ∑ a, ρ (B (j.elim (.inr ()) .inl) a) • E.form ρ a, fun _ => sum_mem fun a _ => Submodule.smul_mem _ _ (E.form_mem ρ has a), fun j v => by
      simp only [sum_dotProduct, smul_dotProduct, form_dot, smul_eq_mul, ← map_mul, ← map_sum]; rfl⟩
  refine ⟨r, m, Fintype.linearIndependent_iff.2 fun x z j => ?_, fun t v ne => ?_⟩
  · obtain ⟨v, e⟩ := index (B⁻¹ *ᵥ Pi.single (j.elim (.inr ()) .inl) 1)
    have := congrArg (· ⬝ᵥ (v · : _ → ZMod p)) z
    simp only [sum_dotProduct, smul_dotProduct, val, e, mulVec_smul, mulVec_mulVec, B.mul_nonsing_inv (by simp [det]), one_mulVec] at this
    cases j <;> simpa [Pi.single_apply, apply_ite, unit] using this
  simp only [chart, add_dotProduct, sum_dotProduct, smul_dotProduct, val, Zero.dir]
  generalize B *ᵥ E.int v = y
  conv_rhs => rw [pi_eq_sum_univ' y]; simp only [map_sum, map_smul]
  simp [add_div, sum_div, ne, add_comm, mul_div_assoc, mul_comm]

variable (σ n) in
def shape (T : ℕ) : Matrix (σ ⊕ Unit) (σ ⊕ Unit) (Fld n) := diagonal (Sum.elim (fun _ => (T : Fld n)⁻¹) fun _ => T ^ Fintype.card σ)

theorem exists_apart : ∃ C > (0 : ℝ), ∀ {p} (ρ : 𝓞 (Fld n) →+* ZMod p.1) {c : Crossing n p} {k : ZMod p} {T : ℕ} {D : GL (Fin n) ℚ} {X B : ℝ}, D.1 = E.mat (shape n σ T) →
    c.g = (re D)⁻¹ * shrink n X → E.form ρ (.inr ()) = k • (c.α · : _ → ZMod p) → 0 < X → B ≤ p → C * (B * X) < T → (T ^ Fintype.card σ * (C * (B * X))) ^ fdeg n < p → c.Apart B := by
  obtain ⟨C, C0, h⟩ := E.exists_bound
  refine ⟨C, C0, fun {p} ρ c k T D X B hD hg dir X0 le big small => c.apart_iff.2 ⟨le, fun z near dvd => E.int_injective (funext fun j => ?_)⟩⟩
  have b := (h (D⁻¹.1 *ᵥ (z ·)) (B * X) (mul_nonneg ((norm_nonneg _).trans near) X0.le)).1 fun i => by
    have := (PiLp.norm_apply_le _ i).trans near
    rw [hg, address_mul, ← re_inv, re, joinGL_mulVec] at this
    generalize D⁻¹ = A at this
    simpa [mulVec, dotProduct, address_shrink X0.ne', ← mul_div_assoc, ← sum_div, abs_div, abs_of_pos X0, div_le_iff₀ X0] using this
  have e j : (E.int z j : Fld n) = (shape n σ T *ᵥ E.e (D⁻¹.1 *ᵥ (z ·))) j := by rw [← mat_mulVec, ← hD, mulVec_mulVec, D.mul_inv, one_mulVec, coe_int]
  generalize E.e (D⁻¹.1 *ᵥ (z ·)) = y at b e
  simp only [shape, mulVec_diagonal] at e
  rw [map_zero]
  rcases j with j | j
  · refine Zero.eq_zero_of_norm_lt (ρ := (T : ℝ)⁻¹ * (C * (B * X))) (fun s => by grw [← b s (.inl j)]; simp [e]) ?_
    rcases T.eq_zero_or_pos with rfl | l; exacts [by simp, (inv_mul_lt_one₀ (mod_cast l)).2 big]
  · exact (eq_zero_of_residue ρ).2 (by rw [← form_dot, dir, smul_dotProduct, cast_dot, (ZMod.intCast_zmod_eq_zero_iff_dvd ..).2 dvd, smul_zero])
      (fun s => by grw [← b s (.inr j)]; simp [e]) small

end Coords

omit [HasField n] in
theorem shrink_comm (X : ℝ) (g) : shrink n X * g = g * shrink n X := by unfold shrink; split <;> simp [GeneralLinearGroup.scalar_commute]

end FormsAsCovers.Blur.Gauss
