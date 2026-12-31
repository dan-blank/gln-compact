import ArtinConjecture.SolubleLayers.CharacterMainConjecture.ExplicitReciprocity.Fractions.Main
import ArtinConjecture.SolubleLayers.CharacterMainConjecture.ExplicitReciprocity.Fractions.Zeros
noncomputable section
open Filter Topology
namespace ArtinSoluble.C.Rec.CauchyFormula
open Disc Div
variable {p : ℕ} [Fact p.Prime] {X V : Type} {D : Disc p Unit X} {ρ C ε : ℝ} {c : ℚ → ℂ_[p]} {f g : X → ℂ_[p]}

omit [Fact p.Prime] in
theorem deg_eq (b : Unit → PInvertedNaturals p) : deg b = ((b () : ℚ) : ℝ) := by simp [deg]
theorem rad_eq (x : X) : D.rad x = ‖D.T x () 1‖ :=
  le_antisymm (ReciprocityFractions.rad_le.2 ⟨norm_nonneg _, fun _ => le_rfl⟩) (ReciprocityFractions.le_rad x ())
def part (c : ℚ → ℂ_[p]) (N : ℕ) : M p Unit := .ofFun fun a => c (N - a.e ())

variable (D) in
def tt (x : X) : ℂ_[p] := D.T x () 1
variable (D) in
structure Inv (ρ C : ℝ) (f : X → ℂ_[p]) (c : ℚ → ℂ_[p]) : Prop where
  pos : 0 < ρ
  lt : ρ < 1
  mem : f ∈ D.hol
  null : Tendsto (fun e : ℚ => ‖c e‖ * ρ ^ (e : ℝ)) cofinite (𝓝 0)
  le : ∀ e : ℚ, ‖c e‖ * ρ ^ (e : ℝ) ≤ C
  eq : ∀ e : ℚ, ∑' b, D.coeff f b * c (e - b ()) = if e = 0 then 1 else 0

namespace Inv
variable (h : Inv D ρ C f c)
include h

theorem nonneg : 0 ≤ C := le_trans (by simp) (h.le 0)

theorem aux (N : ℕ) (a : PInvertedNaturals p) (b : ℚ) : ρ ^ N ≤ ρ ^ (b : ℝ) * ρ ^ ((N - (a + b) : ℚ) : ℝ) := by
  rw [← Real.rpow_add h.pos, ← Real.rpow_natCast]
  refine Real.rpow_le_rpow_of_exponent_ge h.pos h.lt.le ?_
  push_cast; linarith [Ser.exponent_nonneg₂ a]

theorem part_apply (N : ℕ) (a : Pole p Unit) : part c N a = c (N - a.e ()) := by
  rw [part, M.ofFun_apply]
  have i : Function.Injective fun a : Pole p Unit => (N - a.e () : ℚ) := fun a b e =>
    Pole.ext (funext fun _ => Subtype.ext (sub_right_injective e))
  refine squeeze_zero_norm (fun a => ?_) (zero_div (ρ ^ N) ▸ (h.null.comp i.tendsto_cofinite).div_const (ρ ^ N))
  rw [le_div_iff₀ (pow_pos h.pos _)]
  exact mul_le_mul_of_nonneg_left (by simpa using h.aux N (a.e ()) 0) (norm_nonneg _)

theorem part_le (N : ℕ) (a : Pole p Unit) (b) : ‖part c N (a.add b)‖ ≤ ρ ^ deg b * (C / ρ ^ N) := by
  rw [h.part_apply, ← mul_div_assoc, le_div_iff₀ (pow_pos h.pos _), deg_eq]
  refine (mul_le_mul_of_nonneg_left (h.aux N (a.e ()) (b ())) (norm_nonneg _)).trans ?_
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (h.le _) (Real.rpow_nonneg h.pos.le _)

theorem dec (N : ℕ) : Dec D (part c N) :=
  ⟨ρ, h.pos, h.lt, C / ρ ^ N, div_nonneg h.nonneg (pow_pos h.pos _).le, fun b =>
    M.norm_le_iff.2 fun a => by rw [Div.mul_mon]; exact h.part_le N a b⟩

theorem mul_apply (N : ℕ) (a : Pole p Unit) : D.mul f (part c N) a = if (N - a.e () : ℚ) = 0 then 1 else 0 := by
  rw [← ((h.dec N).hasSum h.mem a).tsum_eq, ← h.eq]
  simp [h.part_apply, Pole.add, sub_sub]

theorem kill : D.mul f (part c 0) = 0 := by
  ext a
  simp [h.mul_apply, (a.pos ()).ne']

theorem congr {g' : X → ℂ_[p]} (hg' : g' ∈ D.hol) (e : g - g' ∈ D.ideal fun _ : Unit => f) :
    D.mul g (part c 0) = D.mul g' (part c 0) := (h.dec 0).congr (fun _ => h.mem) (fun _ => h.kill) hg' e

end Inv

theorem inv_mul {P Q : X → ℂ_[p]} (hP : D.IsSys fun _ => P) (hQ : D.IsSys fun _ => Q) :
    (D.IsSys fun _ => Q * P) ∧ (D.inv fun _ => P) = D.mul Q (D.inv fun _ => Q * P) := by
  have s : D.IsSys fun _ => Q * P := by
    obtain ⟨P, rfl⟩ : ∃ P' : D.int, P'.1 = P := ⟨⟨P, hP.1 ()⟩, rfl⟩
    obtain ⟨Q, rfl⟩ : ∃ Q' : D.int, Q'.1 = Q := ⟨⟨Q, hQ.1 ()⟩, rfl⟩
    rw [← Subring.coe_mul]
    rw [isSys_iff] at hP hQ ⊢
    refine (le_inf hQ hP).trans ?_
    rw [← Ideal.radical_mul]
    refine Ideal.radical_mono ?_
    simp only [Set.range_const, Ideal.span_pair_mul_span_pair, Ideal.span_le, Set.insert_subset_iff, Set.singleton_subset_iff]
    exact ⟨Ideal.mul_mem_left _ _ (Ideal.subset_span (.inl rfl)), Ideal.mul_mem_right _ _ (Ideal.subset_span (.inl rfl)),
      Ideal.mul_mem_left _ _ (Ideal.subset_span (.inl rfl)), Ideal.subset_span (.inr rfl)⟩
  have e : (Matrix.diagonal fun _ : Unit => Q).mulVec (fun _ => P) = fun _ => Q * P := funext (Matrix.mulVec_diagonal _ _)
  have := inv_eq_mul_det hP.1 (Symb.diag_mem hQ.1) (e ▸ s)
  rw [e] at this
  exact ⟨s, by simpa using this⟩

variable [TopologicalSpace V] {v : V → X}

end ArtinSoluble.C.Rec.CauchyFormula
