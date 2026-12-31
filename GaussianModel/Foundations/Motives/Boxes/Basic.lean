import GaussianModel.Foundations.Motives.Boxes.ThinMarks
import GaussianModel.Foundations.Motives.Readings.DisjointRegisters
import GaussianModel.Foundations.Motives.GaloisMarks.LipschitzAverages
import GaussianModel.Foundations.Motives.FlagGeometry.Symmetry

noncomputable section
namespace GaussianFoundations.Motives
open GaussianFoundations.Flag MeasureTheory ProbabilityTheory Set Filter Real Motives.Boxes
open Integers (PrimePlace placesOver)
variable {L : Lin} [World L] {ℓ r : ℕ} [hℓ : Fact ℓ.Prime] {R : Readings L ℓ Boxes.Digit} {M : Lead R} {S : System ℓ r}

theorem Boxes.isLocallyConstant_act (m : Marking L) : IsLocallyConstant m.act := (IsLocallyConstant.iff_exists_open _).2 fun g =>
  ⟨_, m.field.fixingSubgroup_isOpen.preimage (continuous_const_mul g⁻¹), by simp, fun σ h => by
    symm; simpa [inv_mul_eq_one] using m.act_eq_one _ h⟩

variable [Sheaves L] [Places L] {D : PrimeDivisors L Nat.Primes} (B : Box M S) (F : Frobenii D) (ι t : ℝ) (j n : ℕ) (ξ : ℝ) (A A' : Style D) (g : GalQ)

theorem Boxes.isMarks_act (m : Marking L) : IsMarks D fun ω => m.act (F ω) := .of_frobenius F fun _ => isLocallyConstant_act m

theorem Boxes.isMarks_value {N j} {e : S.Coef N} (h : e ∈ S.V N j) : IsMarks D fun ω => value (F ω) e :=
  .of_frobenius F fun _ => S.isLocallyConstant_value h

@[simps] def Style.push {N j} (A : Style D) (F : Frobenii D) (e : S.V N j) : Style D :=
  { A with shift ω := A.shift ω + value (F ω) e.1, marks_shift := A.marks_shift.map₂ (isMarks_value F e.2) (· + ·) }

theorem Style.norm_le (ω σ δ) : ‖A.strength ω • B.mark j σ δ‖ ≤ 1 := by
  rw [Flag.norm_smul _ (A.strength_mem ω).1]; exact (mul_le_of_le_one_left (by simp) (A.strength_mem ω).2).trans (B.norm_mark_le ..)

namespace Box

theorem isMarks_mark {δ : PrimePlace L → UnitAddCircle} (h : IsMarks D δ) : IsMarks D fun ω => B.mark j (F ω) (δ ω) := by
  simpa [← map_inv, gal_mark] using (isMarks_act F (B.marking j)).map₂ h fun τ δ => τ⁻¹ • B.mark j 1 δ

theorem avg_thin : Avg D (windowLoads ι ξ) (exp (ξ - t)) fun ω => A.strength ω • B.mark j (F ω) (A.shift ω) :=
  avg_windowLoads (A.marks_strength.map₂ (B.isMarks_mark F j A.marks_shift) (· • ·)) ..

@[simp] theorem avg_marking : (B.marking j).avg F ι t ξ = B.box F ι t j ξ := by simp [Marking.avg, thin, ← map_inv, gal_mark]
@[simp] theorem upper_marking (ω k) : (B.marking j).upper F ι t ξ ω k = B.upper F ι t j ξ ω k := by simp [Marking.upper, upper]

variable [Averages L]

@[simp] theorem mean_thin : (B.thin F ι t j ξ A).mean = 0 := by
  simp [thin, mean_average (B.avg_thin F ι t j ξ A), mean_smul _ (A.strength_mem _).1]

theorem norm_thin_le : ‖B.thin F ι t j ξ A‖ ≤ 1 :=
  have h := B.avg_thin F ι t j ξ A
  h.norm_le.trans <| (h.integral_le (by simp) (.of_forall fun _ => A.norm_le B j ..)).trans (by simpa using degree_windowLoads_le ι ξ)

theorem from_thin : R.From (B.digits j) (B.thin F ι t j ξ A) :=
  R.from_average (B.avg_thin F ι t j ξ A) fun _ => In.smul (B.from_mark j _ _) (R.isLat_isMadeWithAuxDigits _) _

theorem avg_gal_thin : Avg D (windowLoads ι ξ) (exp (ξ - t)) fun ω => A.strength ω • B.mark j (F ω * g⁻¹) (A.shift ω) := by
  simpa only [aut_smul, gal_mark] using (B.avg_thin F ι t j ξ A).map (B.gal j g • ·)

theorem gal_thin : B.gal j g • B.thin F ι t j ξ A =
    average D (windowLoads ι ξ) (exp (ξ - t)) fun ω => A.strength ω • B.mark j (F ω * g⁻¹) (A.shift ω) := by
  simp only [thin, ← average_aut (B.avg_thin F ι t j ξ A), aut_smul, gal_mark]

theorem from_gal_thin : R.From (B.digits j) (B.gal j g • B.thin F ι t j ξ A) :=
  B.gal_thin F ι t j ξ A g ▸ R.from_average (B.avg_gal_thin F ι t j ξ A g) fun _ => In.smul (B.from_mark j _ _) (R.isLat_isMadeWithAuxDigits _) _

variable {j n} in
theorem pair_thin_low (h : j ≠ 0) (l : j ≤ n) : 0 ≤ pair (B.gal n g • B.thin F ι t n ξ A) (B.low j n) := by
  rw [gal_thin]
  simpa using (B.avg_gal_thin F ι t n ξ A g).le_pair (C := 0) (B.neutral_low j n) (.of_forall fun ω => by
    rw [pair_smul_left _ _ (A.strength_mem ω).1]; exact mul_nonneg (A.strength_mem ω).1 (B.pair_mark_low _ _ h l))

end Box
end GaussianFoundations.Motives
