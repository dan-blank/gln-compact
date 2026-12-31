import GaussianModel.MaassForms.RemoteFields.DivisorConstruction.Defs
import GaussianModel.Foundations.Existence.Flags.MeasurableFamilies
import GaussianModel.Foundations.Flag.Main
import GaussianModel.Foundations.LargeExtensions.TransferFromExtension
import GaussianModel.Foundations.Nullstellensatz.Shadow.Defs

noncomputable section
namespace Maass.Remote.DivisorConstruction.Interpolate
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Nullstellensatz GaussianFoundations.Flag Filter Topology Set
variable {L L' K : Lin} {α β : Type}

structure Shape (α : Type) where
  S : α → Set Site
  s : α → ℝ
  R : Equiv.Perm Site → α → α → Prop
  countable (a) : (S a).Countable

structure Shape.Has [Sited L] (P : Shape α) (Y : α → L.Sub Unit) : Prop where
  «on» (a) : On (P.S a) (Y a)
  rk_eq (a) : rk (Y a) = P.s a
  le {g a a'} : P.R g a a' → perm g (Y a) ≤ Y a'

variable {P : Shape α}

section
variable [Tensor K] [Complete K] [Tensor L] [Complete L] (𝒰 : Ultrafilter ℕ) {y : ℕ → RankOneConstantFlag K} (h : ∀ n, (y n).LawSupportedIn (Icc 0 1))

variable (K) in
def flagLim : Lim ((FieldUltrapower 𝒰 K).Sub Unit) 𝒰 fun _ : ℕ => K.Sub Unit where
  Rel X a := ulim 𝒰 X = a
  top := ultralimit_top₂
  inf h k := by rw [ultralimit_inf, h, k]
  tendsto h := h ▸ tendsto_rk_ultralimit ..

omit [Complete K] in
include h in
theorem unifSq : UnifSq 𝒰 y := fun _ p => ⟨1, .of_forall fun n =>
  (MeasureTheory.integral_eq_zero_of_ae ((h n).mono fun x m => max_eq_right (sub_nonpos.2 (pow_le_one₀ m.1 m.2)))).trans_le p.le⟩

end
end Maass.Remote.DivisorConstruction.Interpolate
