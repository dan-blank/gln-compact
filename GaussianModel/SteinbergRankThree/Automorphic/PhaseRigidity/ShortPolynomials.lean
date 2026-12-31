import GaussianModel.SteinbergRankThree.Automorphic.PhaseRigidity.Defs

noncomputable section

namespace SteinbergRankThree.Analysis.Phase

open NumberField Finset ComplexConjugate MeasureTheory Automorphic
open Complex (I)

variable {F : Type} [Field F] [NumberField F] {U V : Set (Place F)} {L M N : ℝ} {f g : Hecke F → ℂ} {μ : Measure (Hecke F)} {v : Place F}
  {𝔞 𝔟 𝔠 𝔡 𝔪 : Ideal (𝓞 F)}

structure Fits (U : Set (Place F)) (L : ℝ) (𝔞 : Ideal (𝓞 F)) : Prop where
  ne : 𝔞 ≠ 0
  le : 𝔞.absNorm ≤ Real.exp L
  mem (v : Place F) : v.asIdeal ∣ 𝔞 → v ∈ U

theorem Fits.nonneg (h : Fits U L 𝔞) : 0 ≤ L := by simpa using (one_le_absNorm h.ne).trans h.le

theorem Fits.mul (a : Fits U L 𝔞) (b : Fits V M 𝔟) : Fits (U ∪ V) (L + M) (𝔞 * 𝔟) :=
  ⟨mul_ne_zero a.ne b.ne, by grw [map_mul, Nat.cast_mul, Real.exp_add, a.le, b.le], fun v h => (v.prime.dvd_or_dvd h).imp (a.mem v) (b.mem v)⟩

theorem Fits.isCoprime (a : Fits U L 𝔞) (b : Fits V M 𝔟) (d : Disjoint U V) : IsCoprime 𝔞 𝔟 := by
  by_contra h
  obtain ⟨𝔭, m, l⟩ := Ideal.exists_le_maximal _ (mt Ideal.isCoprime_iff_sup_eq.2 h)
  rw [sup_le_iff] at l
  exact d.notMem_of_mem_left (a.mem ⟨𝔭, m.isPrime, ne_bot_of_le_ne_bot a.ne l.1⟩ (Ideal.dvd_iff_le.2 l.1)) (b.mem _ (Ideal.dvd_iff_le.2 l.2))

def short (U : Set (Place F)) (L : ℝ) : Submodule ℂ (Hecke F → ℂ) := .span ℂ {f | ∃ 𝔞 𝔟, Fits U L (𝔞 * 𝔟) ∧ f = fun ψ => ψ.χ 𝔞 * conj (ψ.χ 𝔟)}

theorem Fits.short (h : Fits U L (𝔞 * 𝔟)) : (fun ψ => ψ.χ 𝔞 * conj (ψ.χ 𝔟)) ∈ short U L := Submodule.subset_span ⟨_, _, h, rfl⟩

@[elab_as_elim] theorem short_induction {P : ∀ f, f ∈ short U L → Prop}
    (one : ∀ 𝔞 𝔟 (h : Fits U L (𝔞 * 𝔟)), P _ h.short) (add : ∀ f g a b, P f a → P g b → P (fun ψ => f ψ + g ψ) (add_mem a b))
    (smul : ∀ c f a, P f a → P (fun ψ => c * f ψ) (Submodule.smul_mem _ c a)) (h : f ∈ short U L) (zero : P (fun _ => 0) (zero_mem _)) : P f h :=
  Submodule.span_induction (by rintro _ ⟨_, _, h, rfl⟩; exact one _ _ h) zero add smul h

theorem short_mono (h : f ∈ short U L) (s : U ⊆ V) (l : L ≤ M) : f ∈ short V M :=
  Submodule.span_mono (by rintro _ ⟨_, _, h, e⟩; exact ⟨_, _, ⟨h.ne, by grw [h.le, l], fun v d => s (h.mem v d)⟩, e⟩) h

theorem short_const_mul (c : ℂ) (h : f ∈ short U L) : (fun ψ => c * f ψ) ∈ short U L := Submodule.smul_mem _ c h

theorem short_const (l : 0 ≤ L) (c : ℂ) : (fun _ => c) ∈ short U L := by
  simpa [-Ideal.one_eq_top] using short_const_mul c (Fits.short (U := U) (L := L) (𝔞 := 1) (𝔟 := 1)
    ⟨by simp, by simpa, fun v h => (v.prime.not_dvd_one (by rwa [mul_one] at h)).elim⟩)

theorem short_mul (a : f ∈ short U L) (b : g ∈ short V M) : (fun ψ => f ψ * g ψ) ∈ short (U ∪ V) (L + M) := by
  have := Submodule.mul_mem_mul a b
  rw [short, short, Submodule.span_mul_span] at this
  refine Submodule.span_mono ?_ this
  rintro _ ⟨_, ⟨𝔞, 𝔟, a, rfl⟩, _, ⟨𝔠, 𝔡, b, rfl⟩, rfl⟩
  exact ⟨𝔞 * 𝔠, 𝔟 * 𝔡, mul_mul_mul_comm 𝔞 𝔟 𝔠 𝔡 ▸ a.mul b, by ext; simp; ring⟩

theorem norm_χ_le (ψ : Hecke F) (𝔞) : ‖ψ.χ 𝔞‖ ≤ 1 := by
  obtain rfl | h := eq_or_ne 𝔞 0
  · simp [-Submodule.zero_eq_bot, -Ideal.zero_eq_bot]
  by_cases c : IsCoprime 𝔞 ψ.𝔪
  exacts [(ψ.norm_eq _ h c).le, by simp [ψ.eq_zero _ c]]

variable [IsProbabilityMeasure μ]

theorem short_integrable (h : f ∈ short U L) : Integrable f μ := by
  induction h using short_induction with
  | one 𝔞 𝔟 h => exact .of_bound Measurable.of_discrete.aestronglyMeasurable 1 (.of_forall fun ψ => by grw [norm_mul, RCLike.norm_conj, norm_χ_le, norm_χ_le, one_mul])
  | add f g _ _ a b => exact a.add b
  | smul c f _ a => exact a.const_mul c
  | zero => simp

namespace Orthogonal

variable (o : Orthogonal 𝔪 μ N)
include o

omit [IsProbabilityMeasure μ] in
theorem mono (l : L ≤ N) : Orthogonal 𝔪 μ L := ⟨o.1, fun _ _ _ n a b => o.2 _ _ _ n (by grw [a, l]) (b.trans l)⟩

omit [IsProbabilityMeasure μ] in
theorem plain (h : Fits U L (𝔞 * 𝔟)) (l : L ≤ N) (n : 𝔞 ≠ 𝔟) : ∫ ψ, ψ.χ 𝔞 * conj (ψ.χ 𝔟) ∂μ = 0 := by
  simpa using (o.mono l).2 𝔞 𝔟 0 n h.le (by simpa using h.nonneg)

omit [IsProbabilityMeasure μ] in
theorem diagonal (h : 𝔞 ≠ 0) : ∃ c, ∀ g : Hecke F → ℂ, ∫ ψ, ψ.χ 𝔞 * conj (ψ.χ 𝔞) * g ψ ∂μ = c * ∫ ψ, g ψ ∂μ := by
  classical
  refine ⟨if IsCoprime 𝔞 𝔪 then 1 else 0, fun g => (integral_congr_ae (o.1.mono ?_)).trans (integral_const_mul ..)⟩
  rintro ψ rfl
  by_cases c : IsCoprime 𝔞 ψ.𝔪
  · simp [c, Complex.mul_conj', ψ.norm_eq _ h c]
  · simp [c, ψ.eq_zero _ c]

theorem mul (a : f ∈ short U L) (b : g ∈ short V M) (d : Disjoint U V) (l : L + M ≤ N) : ∫ ψ, f ψ * g ψ ∂μ = (∫ ψ, f ψ ∂μ) * ∫ ψ, g ψ ∂μ := by
  induction a using short_induction with
  | add f f' a a' i j => simp [add_mul, integral_add, short_integrable a, short_integrable a', short_integrable (short_mul a b),
      short_integrable (short_mul a' b), i, j]
  | smul c f _ i => simp [mul_assoc, integral_const_mul, i]
  | zero => simp
  | one 𝔞 𝔟 a =>
  induction b using short_induction with
  | add g g' b b' i j => simp [mul_add, integral_add, short_integrable b, short_integrable b', short_integrable (short_mul a.short b),
      short_integrable (short_mul a.short b'), i, j]
  | smul c f _ i => simp [mul_left_comm _ c, integral_const_mul, i]
  | zero => simp
  | one 𝔠 𝔡 b =>
  have (𝔞) (h : 𝔞 * 𝔞 ≠ 0) (g : Hecke F → ℂ) : ∫ ψ, ψ.χ 𝔞 * conj (ψ.χ 𝔞) * g ψ ∂μ = (∫ ψ, ψ.χ 𝔞 * conj (ψ.χ 𝔞) ∂μ) * ∫ ψ, g ψ ∂μ := by
    obtain ⟨c, e⟩ := o.diagonal (left_ne_zero_of_mul h)
    rw [e]
    congr 1
    simpa using (e 1).symm
  obtain rfl | m := eq_or_ne 𝔞 𝔟
  · exact this _ a.ne _
  obtain rfl | - := eq_or_ne 𝔠 𝔡
  · rw [mul_comm, ← this _ b.ne]; simp only [mul_comm]
  have c := a.isCoprime b d
  rw [o.plain a (by linarith [b.nonneg]) m, zero_mul, ← o.plain (mul_mul_mul_comm 𝔞 𝔟 𝔠 𝔡 ▸ a.mul b) l fun e => m <| dvd_antisymm
    (c.of_mul_left_left.of_mul_right_right.dvd_of_dvd_mul_right ⟨_, e.symm⟩) (c.of_mul_left_right.of_mul_right_left.dvd_of_dvd_mul_right ⟨_, e⟩)]
  congr! 2
  simp only [map_mul]
  ring

end Orthogonal

end SteinbergRankThree.Analysis.Phase
