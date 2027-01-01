import GaussianModel.Ramanujan.AutomorphicInduction.QuadraticTwist
import GaussianModel.FiniteCovers.CuspForms.AllPrimes.HighlyRamifiedCharacter
import GaussianModel.FiniteCovers.CuspForms.AllPrimes.Rigidity
import GaussianModel.RankTwo.Automorphic.HeckeCharacters.Nonvanishing.Twist
import AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.Examples.EigenformGL2
-- Fact B: L(s, f x ψ) ≠ 0 for Re s ≥ 1 in rank two, from gln's Rankin-Selberg theorem for all ranks (`RankinSelbergContinuation`), not from the rank-two geometry.
-- Classical source: Jacquet-Shalika.
noncomputable section
namespace RankTwoByInduction
open NumberField IsDedekindDomain GaussianFoundations.Ideles Automorphic Standard Rankin RankTwoForms.Statement
open FiniteCoverTheory.Forms.AllPrimesCuspForms
open scoped Classical
variable {F : Type} [Field F] [NumberField F]

/-- A rank-two eigenform as a form of gln's general theory. -/
def formOf (g : Eigenform F) : RamanujanSelberg.Form F := ⟨2, two_pos, g.φ, (GeneralLinearForms.Examples₂.s_one F g).1⟩

/-- The L-function of an eigenform continues to Re s > 0 and does not vanish for Re s ≥ 1. -/
theorem nonvanishing (g : Eigenform F) : ∃ L : ℂ → ℂ, DifferentiableOn ℂ L {s | 0 < s.re} ∧ (∀ s : ℂ, 1 ≤ s.re → L s ≠ 0) ∧
    ∀ s : ℂ, 2 < s.re → HasProd (fun v : {v : Place F | ¬v.asIdeal ∣ g.level} => eulerFactor 1 v.1 (g.α v) (g.β v) s) (L s) := by
  obtain ⟨θ, θ1, one, -⟩ := GeneralLinearForms.Main.Top.s_GammaMultiplicativity_St_triv F
  let S := primeFactors g.level
  have mem (v : Place F) : v ∉ S ↔ ¬v.asIdeal ∣ g.level := not_congr (mem_primeFactors g.level_ne_bot)
  obtain ⟨L, d, nz, ⟨u, e, -⟩ | ⟨-, prod⟩⟩ := GeneralLinearForms.Main.Top.s_RankinSelbergIntegrals_St_G3 F (formOf g) θ S (fun v => {g.α v, g.β v}) (fun _ => {1})
    (fun v h => (GeneralLinearForms.Examples₂.s_one F g).2 v ((mem v).1 h)) fun v _ => one v
  · obtain ⟨v, h⟩ := Infinite.exists_notMem_finset S
    simpa using congrArg Multiset.card (e v h)
  refine ⟨L, d, nz, fun s l => ?_⟩
  refine ((Equiv.subtypeEquivRight mem).hasProd_iff (f := fun v : {v : Place F // ¬v.asIdeal ∣ g.level} => eulerFactor 1 v.1 (g.α v) (g.β v) s)).1 ((prod s l).congr_fun fun v => ?_)
  rw [Function.comp_apply, eulerFactor_one]
  simp [GeneralLinearForms.SatakeSystemBackground.eulerFactorPolynomial, GeneralLinearForms.SatakeSystemBackground.ten, GeneralLinearForms.SatakeSystemBackground.qs, RamanujanSelberg.q, mul_comm]

/-- Fact A for eigenforms. -/
theorem eigen_bound (R : RamanujanBound.Statement.Ramanujan 2) (f : Eigenform F) {v : Place F} (n : ¬v.asIdeal ∣ f.level) : ‖f.α v‖ = 1 ∧ ‖f.β v‖ = 1 := by
  have b := boundAt_of (formOf f) (fun α s => R F v f.φ α (cusp_from (formOf f)) s) _ ((GeneralLinearForms.Examples₂.s_one F f).2 v n)
  exact ⟨b _ (by simp), b _ (by simp)⟩

variable {f : Eigenform F} {ψ : Hecke F}

theorem hasProd_twist (X : Twist f) {s : ℂ} (l : 1 < s.re) : HasProd (fun v => eulerFactor 1 v (f.α v * X.value v) (f.β v * X.value v) s) (X.L s) :=
  (X.sums s l).tsum_eq ▸ hasProd_sym (Complex.ne_zero_of_one_lt_re l) (X.sums s l).summable

/-- `AllPrimesCuspForms.twist_ne_zero`, word for word, from fact A. -/
theorem twist_ne_zero (R : RamanujanBound.Statement.Ramanujan 2) {X : Twist f} (e : ∀ v : Place F, ψ.χ v.asIdeal = X.value v) {s : ℂ} (l : 1 ≤ s.re) : X.L s ≠ 0 := fun z => by
  obtain ⟨g, k⟩ := Opposite.exists_twist f ψ
  obtain ⟨L, d, nz, prod⟩ := nonvanishing g
  let P (v : Place F) (s : ℂ) := (1 - g.α v * (pnorm v : ℂ) ^ (-s)) * (1 - g.β v * (pnorm v : ℂ) ^ (-s))
  have dP (v) : Differentiable ℂ (P v) := by
    have := (differentiable_neg (𝕜 := ℂ)).const_cpow (.inl (Nat.cast_ne_zero.2 (GaussianFoundations.HeckeCharacters₂.isPrimePow_absNorm v).ne_zero))
    exact ((this.const_mul _).const_sub 1).mul ((this.const_mul _).const_sub 1)
  have b (v) : ‖g.α v‖ ≤ 1 ∧ ‖g.β v‖ ≤ 1 := by by_cases m : v ∈ X.S; simp [k, e, Twist.value, m]; simp [k, eigen_bound R f (X.out v m), ψ.norm_le]
  have := eqOn_of_far d ((Differentiable.fun_finsetProd fun v (_ : v ∈ primeFactors g.level) => dP v).mul X.entire).differentiableOn (σ := 2) (by norm_num) (fun s l => ?_)
    (show s ∈ {s : ℂ | 0 < s.re} from one_pos.trans_le l)
  · exact nz s l (this.trans (mul_eq_zero_of_right _ z))
  have l : 2 < s.re := l
  have l' : 1 < s.re := by linarith
  refine ((hasProd_subtype_iff_mulIndicator (s := {v : Place F | ¬v.asIdeal ∣ g.level}) (f := fun v => eulerFactor 1 v (g.α v) (g.β v) s)).1 (prod s l)).unique
    (((hasProd_subtype_iff_mulIndicator.1 ((primeFactors g.level).hasProd (P · s))).mul (hasProd_twist X l')).congr_fun fun v => ?_)
  have n : P v s ≠ 0 := mul_ne_zero (Complex.slitPlane_ne_zero (hasSum_term (b v).1 l' v).2) (Complex.slitPlane_ne_zero (hasSum_term (b v).2 l' v).2)
  simp only [← e, mul_comm _ (ψ.χ _), ← (k v).1, ← (k v).2, Set.mulIndicator_apply, eulerFactor_one, ← mul_inv, Finset.mem_coe, mem_primeFactors g.level_ne_bot, Set.mem_ofPred_eq]
  split_ifs
  exacts [(mul_inv_cancel₀ n).symm, (one_mul _).symm]
end RankTwoByInduction
