import GaussianModel.Foundations.Motives.Crossings.Excess
import GaussianModel.Foundations.Places.Lattice.CutFunction

noncomputable section
namespace RankTwoForms.Square
open GaussianFoundations GaussianFoundations.Sheaf GaussianFoundations.Places GaussianFoundations.Graphs GaussianFoundations.Crossings Lin.Sub Filter Topology MeasureTheory Set
variable {L : Lin} [World L] [Sheaves L] [Places L] {ι : Type} [Finite ι] {X X' Y : L.Sub ι} {J : L.Place → ℝ}

def colength (X Y : L.Sub ι) : L.Place → ℝ := locLen (sheaf X ⊔ sheaf Y)

@[simp] theorem colength_nonneg (X Y : L.Sub ι) (v) : 0 ≤ colength X Y v := locLen_nonneg ..
@[fun_prop] theorem measurable_colength (X Y : L.Sub ι) : Measurable (colength X Y) := measurable_locLen _
@[fun_prop] theorem integrable_colength (X Y : L.Sub ι) : Integrable (colength X Y) := integrable_locLen _

theorem integral_colength_le (x : Bdl X) (y : Bdl Y) : ∫ v, colength X Y v ≤ ht X + ht Y - ht (X ⊓ Y) - ht (X ⊔ Y) := by
  rw [colength, integral_locLen, height_sheaf_sup x y]
  exact sub_le_sub_left (by simpa [x, y] using ht_sat_le_hiddenDegree (sheaf X ⊔ sheaf Y)) _

theorem ae_le_excTo (x : Bdl X) (y : Bdl Y) : ∀ᵐ v, ∀ a ≥ 0, a * exc X Y - colength X Y v ≤ excessUpToDepth X Y v a := by
  filter_upwards [ae_integrableOn_tail (sheaf X ⊔ sheaf Y)] with v i a p
  simp only [excessUpToDepth, excAt_eq_sub x y]
  rw [integral_sub (by simp) (i.mono_set Ioc_subset_Ioi_self)]
  exact sub_le_sub (by simp [p.le]) (setIntegral_mono_set i (.of_forall fun _ => sub_nonneg.2 (corank_le_tail ..)) Ioc_subset_Ioi_self.eventuallyLE)

theorem liouville (x : Bdl X) (y : Bdl Y) (i : Integrable J) (p : 0 ≤ᵐ[volume] J) :
    (∫ v, J v) * exc X Y - excMod J X Y ≤ ht X + ht Y - ht (X ⊓ Y) - ht (X ⊔ Y) := by
  rw [← integral_mul_const, excMod, ← integral_sub (i.mul_const _) (integrable_excessUpToDepth X Y i)]
  refine (integral_mono_ae ((i.mul_const _).sub (integrable_excessUpToDepth X Y i)) (integrable_colength X Y) ?_).trans (integral_colength_le x y)
  filter_upwards [ae_le_excTo x y, p] with v h p using sub_le_comm.1 (h _ p)

end RankTwoForms.Square
