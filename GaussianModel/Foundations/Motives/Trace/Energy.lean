import GaussianModel.Foundations.Statement.Towers
import GaussianModel.Foundations.CurveSquare.Profile

noncomputable section
namespace GaussianFoundations.Motives.Trace
open Filter Topology MeasureTheory Set Rules
open scoped ENNReal
variable {L : Lin} [World L] [Sheaves L] [Places L] {D : PrimeDivisors L Nat.Primes} {Z : Flow} (C : Curve D Z) {φ ψ β : Z → ℝ}

theorem isOpenProfile_indicator (h : IsOpenProfile ψ) {U : Set Z} (u : IsOpen U) : IsOpenProfile (U.indicator ψ) := by
  obtain ⟨c, b⟩ := h.bdd
  have le z : U.indicator ψ z ≤ ψ z := indicator_le_self' (fun z _ => h.nonneg z) z
  refine ⟨indicator_nonneg fun z _ => h.nonneg z, ?_, ⟨c, forall_mem_range.2 fun z => (le z).trans (b ⟨z, rfl⟩)⟩, h.compact.mono (by simp)⟩
  convert h.lsc.inf (u.lowerSemicontinuous_indicator ((h.nonneg 1).trans (b ⟨1, rfl⟩))) using 2 with z
  by_cases m : z ∈ U
  exacts [by simpa [m] using b ⟨z, rfl⟩, by simpa [m] using h.nonneg z]

def rest (ψ : Z → ℝ) : ℝ := (C.energy ψ).toReal - mass ψ * comass ψ

theorem rest_submodular (a : IsOpenProfile φ) (b : IsOpenProfile ψ) (e : C.energy φ ≠ ∞) (f : C.energy ψ ≠ ∞) :
    C.energy (φ ⊔ ψ) ≠ ∞ ∧ C.energy (φ ⊓ ψ) ≠ ∞ ∧ rest C (φ ⊔ ψ) + rest C (φ ⊓ ψ) ≤ rest C φ + rest C ψ := by
  obtain ⟨w, l⟩ := exists_nat_gt (mass (φ ⊔ ψ))
  have s := a.sup b; have i := a.inf b
  have la := (mass_mono a.profile s.profile le_sup_left).trans_lt l
  have lb := (mass_mono b.profile s.profile le_sup_right).trans_lt l
  have li := (mass_mono i.profile a.profile inf_le_left).trans_lt la
  have ba := (C.bdl_K a la).2 e; have bb := (C.bdl_K b lb).2 f
  have sup := C.K_sup a b l
  have anti {χ} (o : IsOpenProfile χ) (l : mass χ < w) (h : φ ⊓ ψ ≤ χ) : C.K w χ ≤ C.K w (φ ⊓ ψ) := by
    simpa [sup_eq_left.2 h] using C.K_sup (w := w) o i (by rwa [sup_eq_left.2 h])
  have inf : C.K w φ ⊔ C.K w ψ = C.K w (φ ⊓ ψ) := eq_of_le_of_rk_le (sup_le (anti a la inf_le_left) (anti b lb inf_le_right)) <| by
    have := rk_sup_add_inf (C.K w φ) (C.K w ψ)
    rw [← sup, C.rk_K s l, C.rk_K a la, C.rk_K b lb] at this
    rw [C.rk_K i li]; linear_combination -this - mass_sup_add_inf a.profile b.profile / w
  have es := (C.bdl_K s l).1 (sup ▸ Bdl.inf ba bb); have ei := (C.bdl_K i li).1 (inf ▸ Bdl.sup ba bb)
  have := mul_le_mul_of_nonneg_left (ht_sup_add_inf ba bb) w.cast_nonneg
  rw [inf, ← sup, mul_add, mul_add, C.ht_K s l es, C.ht_K i li ei, C.ht_K a la e, C.ht_K b lb f] at this
  exact ⟨es, ei, by unfold rest; linear_combination this - w * comass_sup_add_inf a.profile b.profile⟩

variable {Γ : Type*} {s : Z → Γ}

def part (s : Z → Γ) (γ : Γ) (ψ : Z → ℝ) : Z → ℝ := (s ⁻¹' {γ}).indicator ψ

theorem part_apply [DecidableEq Γ] (γ z) : part s γ ψ z = if s z = γ then ψ z else 0 := by split_ifs with h <;> simp [part, h]
theorem isOpenProfile_part (c : IsLocallyConstant s) (h : IsOpenProfile ψ) (γ) : IsOpenProfile (part s γ ψ) := isOpenProfile_indicator h (c _)

end GaussianFoundations.Motives.Trace
