import ArtinConjecture.SolubleLayers.PadicPeriods.Residues.Logarithm
noncomputable section
open Filter Topology
open scoped Matrix
namespace ArtinSoluble.P.LubinTateResidues
open Phase Phase.LT
set_option linter.unusedSectionVars false
variable {p : ℕ} [hp : Fact p.Prime] {C : Type} [NormedField C] [NormedAlgebra (PadicAlgCl p) C] [IsUltrametricDist C]
  [CompleteSpace C] {B : Boundary p C} {f : ℕ} {κ : Type} [Field κ] [Fintype κ] [CharP κ p] {L : Cover B f κ} {n : ℕ}
  {d : Type} [Fintype d] [DecidableEq d]
local notation "𝕠" => WittVector p κ

section Close
variable {α β : Type} {U U' : Set α} {F G F' G' : α → C}

def Close (U : Set α) (F G : α → C) : Prop := ∃ c < 1, ∀ x ∈ U, ‖F x / G x - 1‖ ≤ c

theorem Close.one (h : Close U F G) {x} (hx : x ∈ U) : ‖F x / G x‖ = 1 := by
  obtain ⟨c, hc, h⟩ := h
  exact (neq (b := 1) (by rw [norm_one]; exact (h x hx).trans_lt hc)).trans norm_one

theorem Close.ne (h : Close U F G) {x} (hx : x ∈ U) : F x ≠ 0 ∧ G x ≠ 0 :=
  div_ne_zero_iff.1 (norm_pos_iff.1 (by rw [h.one hx]; simp))

theorem Close.norm (h : Close U F G) {x} (hx : x ∈ U) : ‖F x‖ = ‖G x‖ := eq_of_div_eq_one (by simpa using h.one hx)

theorem Close.congr (h : Close U F G) (e : ∀ x ∈ U, F' x / G' x = F x / G x) : Close U F' G' :=
  Exists.imp (fun _ h => ⟨h.1, fun x hx => e x hx ▸ h.2 x hx⟩) h

theorem Close.comp (h : Close U F G) {V : Set β} (φ : β → α) (k : ∀ x ∈ V, φ x ∈ U) : Close V (fun x => F (φ x)) fun x => G (φ x) :=
  Exists.imp (fun _ h => ⟨h.1, fun x hx => h.2 _ (k x hx)⟩) h

theorem Close.mul (h : Close U F G) (k : Close U F' G') : Close U (fun x => F x * F' x) fun x => G x * G' x := by
  obtain ⟨c, hc, H⟩ := id h; obtain ⟨c', hc', K⟩ := k
  refine ⟨_, max_lt hc hc', fun x hx => ?_⟩
  simpa [mul_div_mul_comm] using norm_mul_sub_mul_le (r := max c c') (h.one hx).le norm_one.le (le_max_of_le_left (H x hx)) (le_max_of_le_right (K x hx))

theorem Close.prod {ι : Type} (s : Finset ι) {F G : ι → α → C} (h : ∀ i ∈ s, Close U (F i) (G i)) :
    Close U (fun x => ∏ i ∈ s, F i x) fun x => ∏ i ∈ s, G i x := by
  induction s using Finset.cons_induction with
  | empty => exact ⟨0, by simp⟩
  | cons i s hi ih => rw [Finset.forall_mem_cons] at h; simpa only [Finset.prod_cons] using h.1.mul (ih h.2)

theorem Close.trans (h : Close U F G) (k : Close U G G') : Close U F G' :=
  (h.mul k).congr fun x hx => by have := (h.ne hx).2; field_simp

theorem Close.symm (h : Close U F G) : Close U G F := by
  obtain ⟨c, hc, H⟩ := id h
  refine ⟨c, hc, fun x hx => le_of_eq_of_le ?_ (H x hx)⟩
  rw [div_sub_one (h.ne hx).1, div_sub_one (h.ne hx).2, norm_div, norm_div, h.norm hx, norm_sub_rev]

end Close

variable {S : Set d} {U : Set (d → L.X)} {F G : (d → L.X) → C} {h : ℕ} {r r' : ℝ} {ρ : d → B.T}

variable (L) in
def Ann (h : ℕ) (r : ℝ) : Prop := ∃ s, 1 < s ∧ s < (p : ℝ) ^ f ∧ r = ϖ L ^ (s * ((p : ℝ) ^ f) ^ h)

theorem one_lt_prime_pow_div_prime (L : Cover B f κ) : 1 < (p : ℝ) ^ f / p := (one_lt_div pR0).2 (lt_self_pow₀ pR L.two_le)

theorem ann_rad (h) : Ann L h ‖L.rad h‖ := ⟨_, one_lt_prime_pow_div_prime L, div_lt_self (pow_pos pR0 _) pR, ϖ_rad h⟩

theorem Ann.pos (a : Ann L h r) : 0 < r := by obtain ⟨s, -, -, rfl⟩ := a; exact ϖ_rpow_pos _

theorem Ann.lt (a : Ann L h r) : r < 1 := by
  obtain ⟨s, k, -, rfl⟩ := a
  have := pR0 (p := p)
  exact Real.rpow_lt_one ϖ_pos.le ϖ_lt (by positivity)

theorem Ann.cen (a : Ann L h r) {b : 𝕠} (hb : (p : 𝕠) ^ h ∣ b) : ‖b • L.ξ‖ < r := by
  obtain ⟨s, -, k, rfl⟩ := a
  have := pR0 (p := p)
  refine (L.norm_dvd hb _).trans_lt ?_
  rw [← L.norm_ppow, ϖ_ξ', ϖ_lt_iff]; gcongr

theorem rad_of_ann (a : ∀ i, Ann L h ‖ρ i‖) : Rad ρ := ⟨fun i => norm_pos_iff.1 (a i).pos, fun i => (a i).lt⟩

end ArtinSoluble.P.LubinTateResidues
