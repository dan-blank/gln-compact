import GaussianModel.SteinbergRankThree.Line.Dilation.ExactLines
import GaussianModel.SteinbergRankThree.Line.Box.Main
import GaussianModel.SteinbergRankThree.Line.Legs.Periods
import GaussianModel.SteinbergRankThree.Line.BalancedPatterns.Defs

noncomputable section
namespace SteinbergRankThree.Line.Stretch
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Integers GaussianFoundations.Motives Maass Maass.Legs Filter Topology Finset MeasureTheory NumberField.mixedEmbedding
open scoped Classical

variable {τ : Scale} {F : Type} [Field F] [NumberField F] {L L' : Lin} [World L] [World L'] {𝒯 : Ultrafilter ℕ} {e : ℕ → ℕ+}
  (Λ : ModelUltralimit 𝒯 (fun _ => L) (fun t => e t) L') (W : AllFields τ L) (j : F →+* Qbar) (u : Dial L) {s : ℝ} {d : ℕ}

local notation "𝓜" => Wide.toMatrices (AllFields.wide W j)
local notation "𝓜'" => Wide.toMatrices (AllFields.wide (AllFields.stretch Λ fun _ => W) j)

@[simps] def pattern {E : Type} [NormedAddCommGroup E] [MeasureSpace E] (P : Pattern L E) : Pattern L' E :=
  ⟨fun z => const Λ (P z), (P.finite.image (const Λ ·)).subset (Set.range_comp ..).le, fun _ => neutral_const Λ (P.neutral _), by simpa using P.bounded,
    P.steady.mono fun _ h => h.mono fun _ => congrArg _, by simpa only [ne_eq, const_eq_top] using P.pos⟩

theorem _root_.SteinbergRankThree.Line.Balanced.stretch {P : Pattern L (Fin d → ℝ)} {δ ρ} (b : Balanced P δ ρ) : Balanced (pattern Λ P) δ ρ :=
  ⟨fun u h => (const_eq_top Λ).2 (b.eq_top u h), fun u h => ((const Λ).rk_eq _).trans (b.rk_eq u h),
    fun {_ _ C} i => b.le_of_mem (i.comp ((const Λ).toPartialRankEmbedding (C.preimage (const Λ).toHom)) fun _ _ _ => id)⟩

variable (P : Pattern L (mixedSpace F))

@[simp] theorem mark_pattern (z) : (pattern Λ P).mark z = const Λ (P.mark z) := by unfold Pattern.mark; split <;> simp
variable {z : Ideles.Adele F} (o : ∀ y, On u.sitesᶜ (P y)) (top : P.mark z = ⊤)
include o top

end SteinbergRankThree.Line.Stretch
