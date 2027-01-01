import ArtinConjecture.SolubleLayers.LinearMethod.LocalClassFieldTheory
import ArtinConjecture.SolubleLayers.LinearMethod.BoundaryVectors.PrincipalUnits
import ArtinConjecture.SolubleLayers.CharacterMainConjecture.Zeta.ClassNumber.Local
noncomputable section
namespace ArtinSoluble.L.Purity₂.WreathDefect
open Filter Topology PadicInt
variable {p : ℕ} [hp : Fact p.Prime] {K M : PField p} [FiniteDimensional ℚ_[p] K] [FiniteDimensional ℚ_[p] M]

theorem exists_gal (f : Kˣ → ℤ_[p]) (h : ∀ u v, f (u * v) = f u + f v) : ∃ φ : K.fixingSubgroup →ₜ* Multiplicative ℤ_[p], ∀ u, onUnits φ u = .ofAdd (f u) := by
  let F : Kˣ →* Multiplicative ℤ_[p] := .mk' (fun u => .ofAdd (f u)) h
  refine (onUnits_surjective ⟨F, continuous_of_continuousAt_one F ?_⟩).imp fun _ e => DFunLike.congr_fun e
  rw [ContinuousAt, map_one]
  refine (Metric.tendsto_nhds (u := f) (a := 0)).2 fun ε e => ?_
  obtain ⟨n, hn⟩ := exists_pow_neg_lt p e
  filter_upwards [(Units.continuous_val.tendsto (1 : Kˣ)).eventually (Vec.CoefficientExtension₂.eventually_root p K (NeZero.ne (p ^ n)))] with u ⟨y, l, hy⟩
  lift y to Kˣ using Ne.isUnit (ne_zero_pow (NeZero.ne _) (hy.trans_ne u.ne_zero))
  rw [← Units.ext (u := y ^ p ^ n) hy, show f (y ^ p ^ n) = p ^ n • f y from map_pow F _ _, dist_zero_right, nsmul_eq_mul, norm_mul, Nat.cast_pow, norm_p_pow]
  exact (mul_le_of_le_one_right (by positivity) (norm_le_one _)).trans_lt hn

variable {ι : Type} [Fintype ι] {r : ι → PadicAbsoluteGaloisGroup₂ p}

end ArtinSoluble.L.Purity₂.WreathDefect
