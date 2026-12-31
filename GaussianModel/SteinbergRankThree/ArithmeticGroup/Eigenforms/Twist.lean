import GaussianModel.SteinbergRankThree.ArithmeticGroup.Eigenforms.Chambers
import GaussianModel.SteinbergRankThree.ArithmeticGroup.CocompactLattice

noncomputable section

namespace SteinbergRankThree

open NumberField GaussianFoundations.Ideles Filter Topology Matrix

section
variable [Datum] {K : Type} [NormedField K] {e : Split K} {v : Place E}

theorem Forms.exists_central {x : ℝ} (h : 0 < x) : ∃ z, modulus (central z) * x = 1 := by
  let z t := Units.map (Away.proj lam).toMonoidHom (realIdele E t)
  have a t : Away.idele (z t) = realIdele E t := Units.ext <| show Away.adele (Away.proj lam _) + _ = _ from Adele.ext (by simp) fun w => by
    obtain rfl | h := eq_or_ne w lam
    · simp
    · simp [ev_adeleAt_ne h, Away.ev_proj h]
  have b u : unitReducedNorm₂ (central u) = u ^ 3 := Units.ext (by simp)
  refine ⟨z (Real.log x / 3), ?_⟩
  simp [modulus, b, a, ← Real.exp_nat_mul, mul_div_cancel₀, Real.exp_neg (Real.log x), Real.exp_log h, h.ne']

end

namespace Forms

def power (t x : ℝ) : Circle := .exp (t * Real.log x)

variable {t x y : ℝ}

@[simp] theorem power_one : power t 1 = 1 := by simp [power]
@[simp] theorem power_inv : power t x⁻¹ = (power t x)⁻¹ := by simp [power]
@[simp] theorem power_pow (n : ℕ) : power t (x ^ n) = power t x ^ n := by simp [power, mul_left_comm t]

variable [Datum]

structure IsEigen (ω : Scalˣ →ₜ* Circle) (N : ℕ) (α : Place E → Fin 3 → ℂ) (φ : Addrˣ → GL (Fin 3) ℚ_[ℓ] → ℂ) : Prop where
  continuous : Continuous fun x : _ × _ => φ x.1 x.2
  left (δ h s) : φ (unitAddr δ * h) (unitMat δ * s) = φ h s
  centre (z h s) : φ (central z * h) s = ω z * φ h s
  right (h s) : ∀ k ∈ level N, φ (h * k) s = φ h s
  satake : ∀ᶠ v in cofinite, ∀ (p : ℕ) [Fact p.Prime] (e : Split ℚ_[p]), e.IsAt v → e.Integral → ∀ h s, HasSatake (fun m => φ (h * e.gl m) s) (α v)

namespace IsEigen

variable {ω N α} {φ φ' : Addrˣ → GL (Fin 3) ℚ_[ℓ] → ℂ} (F : IsEigen ω N α φ)
include F

theorem mul_right (c) : IsEigen ω N α fun h s => φ h (s * c) :=
  ⟨F.continuous.comp (continuous_id.prodMap (continuous_mul_const c)), fun δ h s => by rw [mul_assoc, F.left], fun _ _ _ => F.centre ..,
    fun _ _ => F.right _ _, F.satake.mono fun _ a p _ e t i _ _ => a p e t i _ _⟩

theorem add (F' : IsEigen ω N α φ') : IsEigen ω N α fun h s => φ h s + φ' h s :=
  ⟨F.continuous.add F'.continuous, by simp [F.left, F'.left], by simp [F.centre, F'.centre, mul_add], fun h s k m => by rw [F.right _ _ _ m, F'.right _ _ _ m],
    (F.satake.and F'.satake).mono fun _ a p _ e t i h s => (a.1 p e t i h s).add (a.2 p e t i h s)⟩

end IsEigen

end Forms

end SteinbergRankThree
