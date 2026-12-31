import Functoriality.SmallRank.EllipticCurves.LocalGlobalCompatibility.ConstantTraceCosets
import Functoriality.SmallRank.EllipticCurves.LocalGlobalCompatibility.MultiplicativeLocalFactor
import Functoriality.SmallRank.GaloisRepresentations.LocalLiftingRings.AnalyticCurves
section
open scoped Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory NumberField
open AutomorphicRepresentationsGL (Cusp)
noncomputable section
namespace TotallyRealModularity.TateModuleCompatibility
variable {l : ℕ} [Fact l.Prime]

theorem pos_deg {x : Pt} {g : G} (hg : g ∈ x.W) {d : ℕ} (hd : deg x.k x.P g = d) :
    g ∈ Gal x.k ∧ (∀ y : Zb, g • y - y ^ (x.q ^ d) ∈ x.P) ∧
      ∃ φ τ, IsFrob x.k x.P φ ∧ τ ∈ LocalInertiaGroup x.k x.P ∧ g = φ ^ d * τ := by
  have := x.fd; have := x.max
  obtain ⟨φ, hφ⟩ := WeilDeligneTheory.ex_frob x.k x.P
  have hτ := WeilDeligneTheory.frob_dec hφ hg
  rw [hd, zpow_natCast] at hτ
  have ge : g = φ ^ d * ((φ ^ d)⁻¹ * g) := by group
  refine ⟨((weil'.le x).2 hg).2, fun y => ?_, φ, _, hφ, hτ, ge⟩
  rw [ge]
  exact ConstantTraceCosets.mul_inertia_smul_sub_pow_mem (pow_mem (WeilDeligneTheory.frob_loc hφ).1 d) (PolarisedDeformation.ke.frob_pow hφ d) hτ.1 y

theorem dimP_shift_eq {x : Pt} (c : ℝ) (φ : Par x) : SymmetricPowerDeduction.Loc.parameterDim (SymmetricPowerDeduction.Loc.shift c φ) = SymmetricPowerDeduction.Loc.parameterDim φ := by
  simp [SymmetricPowerDeduction.Loc.parameterDim, SymmetricPowerDeduction.Loc.shift, Multiset.map_map]

theorem nrm_sqrt (x : Pt) {g : G} {d : ℕ} (hd : deg x.k x.P g = -d) :
    nrm x.k x.P (((1 - ((2 : ℕ) : ℝ)) / 2 : ℝ) : ℂ) g = ((√((x.q ^ d : ℕ) : ℝ) : ℝ) : ℂ) := by
  rw [nrm_real, hd]
  congr 1
  rw [Real.sqrt_eq_rpow, Nat.cast_pow, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
  congr 1; push_cast; ring

theorem eps_pow (g : G) (d : ℕ) : eps l (g ^ d) = eps l g ^ d := by
  induction d with
  | zero =>
    have h := LocalLiftingRing.B.eps_mul (l := l) 1 1
    rw [mul_one] at h
    have h0 : eps l 1 ≠ 0 := by simp [eps]
    rw [pow_zero, pow_zero]
    exact (mul_eq_left₀ h0).1 h.symm
  | succ d ih => rw [pow_succ, LocalLiftingRing.B.eps_mul, ih, pow_succ]

theorem eps_pos {x : Pt} (hl : (l : Zb) ∉ x.P) {g : G} (hg : g ∈ x.W) {d : ℕ} (hd : deg x.k x.P g = d) :
    eps l g = (x.q : Ql l) ^ d := by
  obtain ⟨-, -, φ, τ, hφ, hτ, rfl⟩ := pos_deg hg hd
  rw [LocalLiftingRing.B.eps_mul, LocalLiftingRing.B.cyclotomicChar_eq_one_of_mem_inertia x.max hl hτ.1, mul_one, eps_pow, LocalLiftingRing.B.eps_frob x.max hl hφ]

theorem units_inv {δ : G → ℤˣ} {H : Subgroup G} (hh : ∀ g ∈ H, ∀ h ∈ H, δ (g * h) = δ g * δ h) {g : G}
    (hg : g ∈ H) : δ g⁻¹ = δ g := by
  have h1 := hh 1 (one_mem _) 1 (one_mem _)
  rw [mul_one] at h1
  have one : δ 1 = 1 := left_eq_mul.1 h1
  have h2 := hh g hg g⁻¹ (inv_mem hg)
  rw [mul_inv_cancel, one] at h2
  rw [eq_inv_of_mul_eq_one_right h2.symm, Int.units_inv_eq_self]

theorem chP_singleton_apply {x : Pt} (a : IrrF x × ℝ) (g : G) :
    chP x ({a} : Par x) g = a.1.1.1 g * seg x a.1.2 a.2 g := by
  show (Multiset.map (fun a : IrrF x × ℝ => a.1.1.1 * seg x a.1.2 a.2) ({a} : Multiset (IrrF x × ℝ))).sum g = _
  rw [Multiset.map_singleton, Multiset.sum_singleton]; rfl

end TotallyRealModularity.TateModuleCompatibility
end
end
