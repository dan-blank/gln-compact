import Functoriality.SmallRank.AutomorphicForms.RankOne.Defs
import Functoriality.SmallRank.LFunctions.LocalRankinSelberg.LocalConverseTheorem
import Functoriality.SmallRank.PadicGroups.LocalLanglands.GaloisTransport
import Functoriality.SmallRank.PadicGroups.MetaplecticCover.ParabolicSubgroups
import Functoriality.SmallRank.AutomorphicForms.GenericTransfer.ShahidiLocalCoefficient
section
open NumberField Matrix MeasureTheory MeasureTheory.Measure Filter Topology
open scoped ENNReal NNReal Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace LocalCoefficients.SymplecticLocalCoefficients₂
open AutomorphicRepresentationsGL AutomorphicRepresentationsGL.Sp AdelicSymplecticBasics SymplecticTransfer
open AutomorphicComparison (Rp GLv)
variable {F : Type} [Field F] [NumberField F] {v : Pl F}
def nu (v : Pl F) : Measure (Fv F v) := (localFieldHaar v).withDensity fun x => ((‖x‖₊⁻¹ : ℝ≥0) : ℝ≥0∞)
instance : SFinite (nu v) := by unfold nu; infer_instance
theorem eq_one_of_unitriangular_fin_one {u : GLv (Fin 1) v} (h : UniT u) : u = 1 := Units.ext (Matrix.ext fun i j => h i j (Subsingleton.elim i j).ge)
end LocalCoefficients.SymplecticLocalCoefficients₂
end
end
section
open NumberField Matrix MeasureTheory MeasureTheory.Measure Filter Topology
open scoped ENNReal NNReal Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace LocalCoefficients.SymplecticLocalCoefficients₂
open AutomorphicRepresentationsGL AutomorphicRepresentationsGL.Sp AdelicSymplecticBasics SymplecticTransfer
open AutomorphicComparison (Rp GLv)
variable {F : Type} [Field F] [NumberField F] {v : Pl F}
structure IsQuasiCharacter₃ (κ : Fv F v → ℂ) : Prop where
  mul : ∀ x y, κ (x * y) = κ x * κ y
  one : κ 1 = 1
  zero : κ 0 = 0
  loc : ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧ ∀ u, ‖u - 1‖ ≤ δ → κ u = 1
variable {κ φ : Fv F v → ℂ}
theorem IsQuasiCharacter₃.inv (h : IsQuasiCharacter₃ κ) (x) : κ x⁻¹ = (κ x)⁻¹ := by
  by_cases e : x = 0
  · simp [e, h.zero]
  · exact eq_inv_of_mul_eq_one_left (by rw [← h.mul, inv_mul_cancel₀ e, h.one])
theorem IsQuasiCharacter₃.ne (h : IsQuasiCharacter₃ κ) {x} (e : x ≠ 0) : κ x ≠ 0 :=
  left_ne_zero_of_mul_eq_one (b := κ x⁻¹) (by rw [← h.mul, mul_inv_cancel₀ e, h.one])
theorem IsQuasiCharacter₃.near (h : IsQuasiCharacter₃ κ) : ∃ δ : ℝ, 0 < δ ∧ ∀ x a, x ≠ 0 → ‖a‖ ≤ δ * ‖x‖ → κ (x + a) = κ x := by
  obtain ⟨δ, d0, -, H⟩ := h.loc
  refine ⟨δ, d0, fun x a hx ha => ?_⟩
  rw [show x + a = x * (1 + a / x) by field_simp, h.mul, H (1 + a / x), mul_one]
  rwa [add_sub_cancel_left, norm_div, div_le_iff₀ (norm_pos_iff.2 hx)]
theorem IsQuasiCharacter₃.cont (h : IsQuasiCharacter₃ κ) {x} (hx : x ≠ 0) : ContinuousAt κ x := by
  obtain ⟨δ, d0, H⟩ := h.near
  refine (continuousAt_const (y := κ x)).congr ?_
  filter_upwards [Metric.closedBall_mem_nhds x (mul_pos d0 (norm_pos_iff.2 hx))] with y hy
  rw [← H x (y - x) hx (by simpa [dist_eq_norm] using hy), add_sub_cancel]
theorem IsQuasiCharacter₃.meas (h : IsQuasiCharacter₃ κ) : Measurable κ :=
  measurable_of_continuousOn_compl_singleton 0 fun _ hx => (h.cont hx).continuousWithinAt
theorem norm_one_of {u : Fv F v} (h : ‖u - 1‖ < 1) : ‖u‖ = 1 := by
  have := IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (x := u - 1) (y := 1) (by simpa using h.ne)
  simpa [h.le] using this
theorem IsQuasiCharacter₃.tw (h : IsQuasiCharacter₃ κ) (z : ℂ) : IsQuasiCharacter₃ fun x => κ x * (‖x‖ : ℂ) ^ z :=
  ⟨fun x y => by
    rw [h.mul, norm_mul, Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg (norm_nonneg _) (norm_nonneg _)]; ring,
   by simp [h.one], by simp [h.zero], h.loc.imp fun δ ⟨a, b, c⟩ => ⟨a, b, fun u hu => by
    simp [c u hu, norm_one_of (hu.trans_lt b)]⟩⟩
def BoundedOnBalls (κ : Fv F v → ℂ) : Prop := ∀ R : ℝ, ∃ C : ℝ, ∀ x, ‖x‖ ≤ R → ‖κ x‖ ≤ C
variable (ψ : AddChar (Fv F v) Circle)
def ee (x : Fv F v) : ℂ := ψ (x * 2⁻¹)
def u0 : Fv F v := Classical.epsilon fun u => ee ψ u ≠ 1
variable {ψ} (hc : Continuous ψ) (h1 : ψ ≠ 1)
include hc
include h1
omit hc h1 in
theorem IsQuasiCharacter₃.far (h : IsQuasiCharacter₃ κ) (u) : ∃ R : ℝ, ‖u‖ ≤ R ∧ ∀ x, R < ‖x‖ → κ (x + u) = κ x := by
  obtain ⟨δ, d0, H⟩ := h.near
  refine ⟨max ‖u‖ (‖u‖ / δ), le_max_left _ _, fun x hx => H x u
    (norm_pos_iff.1 (((norm_nonneg _).trans (le_max_left _ _)).trans_lt hx)) ?_⟩
  have := ((le_max_right _ _).trans_lt hx).le
  rwa [div_le_iff₀' d0] at this
end LocalCoefficients.SymplecticLocalCoefficients₂
end
end
section
open NumberField Matrix MeasureTheory MeasureTheory.Measure Filter Topology
open scoped ENNReal NNReal Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace LocalCoefficients.SymplecticLocalCoefficients₂
open AutomorphicRepresentationsGL AutomorphicRepresentationsGL.Sp AdelicSymplecticBasics SymplecticTransfer
open AutomorphicComparison (Rp GLv)
variable {F : Type} [Field F] [NumberField F] {v : Pl F}
abbrev G2 (v : Pl F) := Sp 1 (Fv F v)
def ga (g : G2 v) := g.val (.inl 0) (.inl 0)
def gb (g : G2 v) := g.val (.inl 0) (.inr 0)
def gc (g : G2 v) := g.val (.inr 0) (.inl 0)
def gd (g : G2 v) := g.val (.inr 0) (.inr 0)
theorem forall_fin_one_sum_fin_one {p : Fin 1 ⊕ Fin 1 → Prop} : (∀ a, p a) ↔ p (.inl 0) ∧ p (.inr 0) := by
  simp [Sum.forall, Fin.forall_fin_one]
theorem ext_of_four_entries_eq {g h : G2 v} (a : ga g = ga h) (b : gb g = gb h) (c : gc g = gc h) (d : gd g = gd h) : g = h :=
  Subtype.ext (Matrix.ext (forall_fin_one_sum_fin_one.2 ⟨forall_fin_one_sum_fin_one.2 ⟨a, b⟩, forall_fin_one_sum_fin_one.2 ⟨c, d⟩⟩))
def mk (a b c d : Fv F v) (h : a * d - b * c = 1) : G2 v :=
  ⟨fromBlocks (of fun _ _ => a) (of fun _ _ => b) (of fun _ _ => c) (of fun _ _ => d), by
    rw [SymplecticGroup.mem_iff]
    refine Matrix.ext (forall_fin_one_sum_fin_one.2 ⟨forall_fin_one_sum_fin_one.2 ⟨?_, ?_⟩, forall_fin_one_sum_fin_one.2 ⟨?_, ?_⟩⟩) <;>
      simp [Matrix.J, mul_apply, Fintype.sum_sum_type] <;> grind⟩
@[simp] theorem upperLeft_mk (a b c d : Fv F v) (h) : ga (mk a b c d h) = a := rfl
@[simp] theorem upperRight_mk (a b c d : Fv F v) (h) : gb (mk a b c d h) = b := rfl
@[simp] theorem gc_mk (a b c d : Fv F v) (h) : gc (mk a b c d h) = c := rfl
@[simp] theorem lowerRight_mk (a b c d : Fv F v) (h) : gd (mk a b c d h) = d := rfl
@[simp] theorem upperLeft_mul (g h : G2 v) : ga (g * h) = ga g * ga h + gb g * gc h := by simp [ga, gb, gc, mul_apply]
@[simp] theorem gb_mul_eq (g h : G2 v) : gb (g * h) = ga g * gb h + gb g * gd h := by simp [ga, gb, gd, mul_apply]
@[simp] theorem gc_mul (g h : G2 v) : gc (g * h) = gc g * ga h + gd g * gc h := by simp [ga, gd, gc, mul_apply]
@[simp] theorem lowerRight_mul₂ (g h : G2 v) : gd (g * h) = gc g * gb h + gd g * gd h := by simp [gd, gb, gc, mul_apply]
@[simp] theorem upperLeft_one : ga (1 : G2 v) = 1 := rfl
@[simp] theorem upperRight_one : gb (1 : G2 v) = 0 := rfl
@[simp] theorem gc_one : gc (1 : G2 v) = 0 := rfl
@[simp] theorem lowerRight_one : gd (1 : G2 v) = 1 := rfl
theorem gdet (g : G2 v) : ga g * gd g - gb g * gc g = 1 := by
  have := congrFun (congrFun (SymplecticGroup.mem_iff.1 g.2) (.inr 0)) (.inl 0)
  simp [Matrix.J, mul_apply, Fintype.sum_sum_type] at this
  unfold ga gb gc gd; grind
theorem ginv (g : G2 v) : g⁻¹ = mk (gd g) (-gb g) (-gc g) (ga g) (by have := gdet g; grind) :=
  inv_eq_of_mul_eq_one_right (by have := gdet g; apply ext_of_four_entries_eq <;> simp <;> grind)
@[simp] theorem upperLeft_inv (g : G2 v) : ga g⁻¹ = gd g := by rw [ginv]; rfl
@[simp] theorem gb_inv_eq_neg (g : G2 v) : gb g⁻¹ = -gb g := by rw [ginv]; rfl
@[simp] theorem gc_inv (g : G2 v) : gc g⁻¹ = -gc g := by rw [ginv]; rfl
@[simp] theorem lowerRight_inv (g : G2 v) : gd g⁻¹ = ga g := by rw [ginv]; rfl
def nn (x : Fv F v) : G2 v := mk 1 x 0 1 (by simp)
def ll (x : Fv F v) : G2 v := mk 1 0 x 1 (by simp)
theorem rad_iff {wt : Fin 1 ⊕ Fin 1 → ℤ} {g : G2 v} (h : wt (.inr 0) < wt (.inl 0)) :
    g ∈ unipotentRadicalSp wt (Fv F v) ↔ g = nn (gb g) := by
  rw [mem_unipotentRadicalSp, Rad, forall_fin_one_sum_fin_one, forall_fin_one_sum_fin_one, forall_fin_one_sum_fin_one]
  simp only [le_refl, h.le, h.not_ge, true_imp_iff, false_imp_iff, and_true]
  exact ⟨fun ⟨a, c, d⟩ => ext_of_four_entries_eq a rfl c d, fun e => by rw [e]; exact ⟨rfl, rfl, rfl⟩⟩
theorem rad_iff' {wt : Fin 1 ⊕ Fin 1 → ℤ} {g : G2 v} (h : wt (.inl 0) < wt (.inr 0)) :
    g ∈ unipotentRadicalSp wt (Fv F v) ↔ g = ll (gc g) := by
  rw [mem_unipotentRadicalSp, Rad, forall_fin_one_sum_fin_one, forall_fin_one_sum_fin_one, forall_fin_one_sum_fin_one]
  simp only [le_refl, h.le, h.not_ge, true_imp_iff, false_imp_iff, true_and]
  exact ⟨fun ⟨⟨a, c⟩, d⟩ => ext_of_four_entries_eq a c rfl d, fun e => by rw [e]; exact ⟨⟨rfl, rfl⟩, rfl⟩⟩
theorem mem_unipotent_iff_eq_upperUnipotent {g : G2 v} : g ∈ MaximalParabolicRadical₂ v 1 0 ↔ g = nn (gb g) := rad_iff (by decide)
theorem mem_NQ' {g : G2 v} : g ∈ localUnipotentRadicalSp (n := 1 + 0) v (-maximalParabolicCocharacter 1 0) ↔ g = ll (gc g) := rad_iff' (by decide)
theorem mem_unipotentRadicalSp_iff_eq_upperUnipotent {g : G2 v} : g ∈ unipotentRadicalSp (wtB 1) (Fv F v) ↔ g = nn (gb g) := rad_iff (by decide)
theorem upperUnipotent_mem_unipotent (x : Fv F v) : nn x ∈ MaximalParabolicRadical₂ v 1 0 := mem_unipotent_iff_eq_upperUnipotent.2 rfl
theorem mem_levi_iff_offDiagonal_eq_zero {g : G2 v} : g ∈ MaximalParabolicLevi v 1 0 ↔ gb g = 0 ∧ gc g = 0 := by
  refine G1.mem_leviSp.trans (forall_fin_one_sum_fin_one.trans (and_congr (forall_fin_one_sum_fin_one.trans ?_) (forall_fin_one_sum_fin_one.trans ?_))) <;>
    simp [show wtL (maximalParabolicCocharacter 1 0) (.inl 0) = 1 from rfl, show wtL (maximalParabolicCocharacter 1 0) (.inr 0) = -1 from rfl, gb, gc]
def ww (v : Pl F) : G2 v := (w0 v 1 0)⁻¹
theorem ww_antidiagonal : ga (ww v) = 0 ∧ gd (ww v) = 0 := by
  have := Classical.epsilon_spec (p := fun w : G2 v =>
    (∀ u ∈ MaximalParabolicRadical₂ v 1 0, w⁻¹ * u * w ∈ localUnipotentRadicalSp (n := 1 + 0) v (-maximalParabolicCocharacter 1 0)) ∧
    (∀ u ∈ localUnipotentRadicalSp (n := 1 + 0) v (-maximalParabolicCocharacter 1 0), w⁻¹ * u * w ∈ MaximalParabolicRadical₂ v 1 0) ∧
    ∀ u ∈ unipotentRadicalSp (wtB (1 + 0)) (Fv F v), u ∈ MaximalParabolicLevi v 1 0 →
      w⁻¹ * u * w ∈ unipotentRadicalSp (wtB (1 + 0)) (Fv F v) ∧ genericCharacterArg 2⁻¹ (w⁻¹ * u * w) = genericCharacterArg 2⁻¹ u)
    ⟨mk 0 1 (-1) 0 (by simp), fun u hu => by
      rw [mem_unipotent_iff_eq_upperUnipotent.1 hu]; exact mem_NQ'.2 (by apply ext_of_four_entries_eq <;> simp [nn, ll]), fun u hu => by
      rw [mem_NQ'.1 hu]; exact mem_unipotent_iff_eq_upperUnipotent.2 (by apply ext_of_four_entries_eq <;> simp [nn, ll]), fun u hu hm => by
      obtain rfl : u = 1 := by rw [mem_unipotentRadicalSp_iff_eq_upperUnipotent.1 hu, (mem_levi_iff_offDiagonal_eq_zero.1 hm).1]; apply ext_of_four_entries_eq <;> rfl
      rw [mul_one, inv_mul_cancel]; exact ⟨one_mem _, rfl⟩⟩
  have a := congrArg gb (mem_NQ'.1 (this.1 _ (upperUnipotent_mem_unipotent 1)))
  have d := congrArg gc (mem_unipotent_iff_eq_upperUnipotent.1 (this.2.1 (ll 1) (mem_NQ'.2 rfl)))
  have K : ∀ w : G2 v, gb (w⁻¹ * nn 1 * w) = 0 → gc (w⁻¹ * ll 1 * w) = 0 → ga w⁻¹ = 0 ∧ gd w⁻¹ = 0 := fun w a d => by
    simp [nn, ll] at a d ⊢
    constructor <;> grind
  exact K _ a d
end LocalCoefficients.SymplecticLocalCoefficients₂
end
end
section
open NumberField Matrix MeasureTheory MeasureTheory.Measure Filter Topology
open scoped ENNReal NNReal Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace LocalCoefficients.SymplecticLocalCoefficients₂
open AutomorphicRepresentationsGL AutomorphicRepresentationsGL.Sp AdelicSymplecticBasics SymplecticTransfer
open AutomorphicComparison (Rp GLv)
variable {F : Type} [Field F] [NumberField F] {v : Pl F}
variable {κ : Fv F v → ℂ} {f : G2 v → ℂ} {ψ : AddChar (Fv F v) Circle}
@[simp] theorem lowerLeft_weyl_mul_upperUnipotent (x : Fv F v) : gc (ww v * nn x) = gc (ww v) := by simp [nn, ww_antidiagonal]
@[simp] theorem lowerRight_weyl_mul_upperUnipotent (x : Fv F v) : gd (ww v * nn x) = gc (ww v) * x := by simp [nn, ww_antidiagonal]
variable (hc : Continuous ψ) (h1 : ψ ≠ 1)
include hc h1
end LocalCoefficients.SymplecticLocalCoefficients₂
end
end
section
open NumberField Matrix MeasureTheory MeasureTheory.Measure Filter Topology
open scoped ENNReal NNReal Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace LocalCoefficients.SymplecticLocalCoefficients₂
open AutomorphicRepresentationsGL AutomorphicRepresentationsGL.Sp AdelicSymplecticBasics SymplecticTransfer
open AutomorphicComparison (Rp GLv)
variable {F : Type} [Field F] [NumberField F] {v : Pl F}
variable {κ : Fv F v → ℂ} {f : G2 v → ℂ} {ψ : AddChar (Fv F v) Circle}
def up (κ : Fv F v → ℂ) (x : Fv F v) : ℂ := κ x * (‖x‖ : ℂ) ^ 2
theorem IsQuasiCharacter₃.up (q : IsQuasiCharacter₃ κ) : IsQuasiCharacter₃ (up κ) := by
  have := q.tw 2
  simp only [Complex.cpow_two] at this
  exact this
variable (hc : Continuous ψ) (h1 : ψ ≠ 1)
include hc h1
end LocalCoefficients.SymplecticLocalCoefficients₂
end
end
