import GaussianModel.Foundations.Statement.GaloisSystems
import GaussianModel.MaassForms.Adelic.Matrix
import GaussianModel.RankTwo.Lattices.RayClasses
import GaussianModel.RankTwo.Planes.Defs
import GaussianModel.RankTwo.BaseField.Windows
import GaussianModel.Foundations.Sheaves.Main
import GaussianModel.Foundations.Sheaves.Reduction.Main
import GaussianModel.Foundations.Sheaves.Reduction.Primes
import GaussianModel.Foundations.CodesAndCurves.Length

noncomputable section
namespace RankTwoForms.Planes
open GaussianFoundations Maass Real Finset
open GaussianFoundations.Motives (Qbar)
variable {τ : Scale} {L : Lin} [World L] {W : AllFields τ L} {V V' : L.Div} {s w : Leg} {a b h l θ θ' : ℝ} {p q : RayPrime}

export _root_.RankTwoForms (prime_pos log_prime_pos)
section
open NumberField IsDedekindDomain Adic
variable {K F : Type} [Field K] [NumberField K] [Field F] [NumberField F] {e : K →+* Qbar} {𝔭 𝔮 : HeightOneSpectrum (𝓞 K)}

def powerAt (W : AllFields τ L) (e : K →+* Qbar) (𝔭 : HeightOneSpectrum (𝓞 K)) (θ : ℝ) : L.Div := (θ * log 𝔭.asIdeal.absNorm) • (W.wide e).div (some 𝔭)

theorem log_absNorm_pos (𝔭 : HeightOneSpectrum (𝓞 K)) : 0 < log 𝔭.asIdeal.absNorm := log_pos (mod_cast NumberField.HeightOneSpectrum.one_lt_absNorm 𝔭)

@[simp] theorem degree_powerAt : ddeg (powerAt W e 𝔭 θ) = θ * log 𝔭.asIdeal.absNorm / Module.finrank ℚ K := by rw [powerAt, map_smul, Wide.divisorDegree_div, W.unit_wide]; rfl
@[simp] theorem powerAt_zero : powerAt W e 𝔭 0 = 0 := by simp [powerAt]
@[gcongr] theorem powerAt_mono (l : θ ≤ θ') : powerAt W e 𝔭 θ ≤ powerAt W e 𝔭 θ' :=
  smul_le_smul_of_nonneg_right (mul_le_mul_of_nonneg_right l (log_absNorm_pos 𝔭).le) ((W.wide e).div_nonneg _)

theorem div_le_part : (W.wide e).div (some 𝔭) ≤ W.part e (some 𝔭) :=
  le_smul_of_one_le_left ((W.wide e).div_nonneg _) (Nat.one_le_cast.2 (Nat.cast_pos.1 (weight_cast_pos _)))

theorem part_le_under (f : F →+* K) : W.part e (some 𝔭) ≤ W.part (e.comp f) (some (Motives.Fields.NumberFieldEmbedding.under f 𝔭)) :=
  (single_le_sum (fun v _ => W.part_nonneg e v) ((mem_placesAbove₂ f (v := some 𝔭)).2 rfl)).trans_eq (W.sum_part ..)

theorem part_le_splitting {r : Nat.Primes} (m : (r.1 : 𝓞 K) ∈ 𝔭.asIdeal) : W.part e (some 𝔭) ≤ W.splitting.div r :=
  (part_le_under (Rat.castHom K)).trans_eq (by rw [Motives.Fields.NumberFieldEmbedding.under_rat.2 m, W.part_rat]; rfl)

theorem power_eq_powerAt : power W p θ = powerAt W datum.emb p.ideal θ := by rw [power, powerAt, p.absNorm_ideal]

theorem power_le (z : 0 ≤ θ) : power W p θ ≤ (θ * log p) • W.splitting.div p.rat :=
  smul_le_smul_of_nonneg_left (div_le_part.trans (part_le_splitting (r := p.rat) (p.absNorm_ideal ▸ p.ideal.asIdeal.absNorm_mem : (p.1 : FldInt) ∈ _))) (mul_nonneg z (log_prime_pos p).le)

end

@[simp] theorem divisorDegree_power : ddeg (power W p θ) = θ * log p / fldDeg := by rw [power, map_smul, Wide.divisorDegree_div, W.unit_wide]; rfl
@[simp] theorem power_zero : power W p 0 = 0 := by simp [power]
@[gcongr] theorem power_mono (l : θ ≤ θ') : power W p θ ≤ power W p θ' := by simp only [power_eq_powerAt, powerAt_mono l]

end RankTwoForms.Planes
