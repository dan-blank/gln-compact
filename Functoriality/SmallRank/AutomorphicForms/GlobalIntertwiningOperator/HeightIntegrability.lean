import Functoriality.SmallRank.AutomorphicForms.ThetaSeries.HeightFunction
import Functoriality.SmallRank.LFunctions.Unfolding.ContragredientInvolution
import Functoriality.SmallRank.AutomorphicForms.ThetaSeries.Nonvanishing
import Functoriality.SmallRank.AutomorphicForms.GenuineSections.CoverSigns
import Functoriality.SmallRank.AutomorphicForms.GlobalIntertwiningOperator.IntegralLemmas
import Functoriality.SmallRank.LFunctions.Unfolding.CosetRepresentatives
import Functoriality.SmallRank.AutomorphicForms.GenuineSections.FinitenessAndBounds
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace SymplecticTransfer.GlobalIntertwining
open AdelicSymplecticBasics
open AdelicThetaCover
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F] {S0 : Finset (Pl F)} {n : ℕ} {κ : ℝ}
  {ψ : GlobalAddCharacter F S0} {m : SymplecticMeasureData F S0 n} {σ0 : Sigma0 F S0 n κ} {ℒ : LT S0 n} {M : Mps ψ n} {C : SemilocalMetaplecticCovers ψ n}
  {l : LeviMeasureData F S0 n} {ε : AdelicMetaplecticGroup C M → ℂ}

theorem ker_comm {z : AdelicMetaplecticGroup C M} (hz : prH C M z = 1) (x : AdelicMetaplecticGroup C M) : z * x = x * z ∧ z * z = 1 := by
  have h1 : ∀ w, z.1.1 w = 1 ∨ z.1.1 w = (C.re w).zz := fun w => ((C.re w).ker _).1 (by rw [proj_real_component_eq, hz]; rfl)
  have h2 : ∀ v, z.1.2 v = 1 ∨ z.1.2 v = (C.fin v).zz := fun v => ((C.fin v).ker _).1 (by rw [pr_fin_eq_prH_component, hz]; rfl)
  have h3 : ∀ v, z.2.1.2 v = 1 ∨ z.2.1.2 v = (M v).zz := fun v => ((M v).ker _).1 (by rw [proj_finite_component_eq, hz]; simp)
  have h4 : z.2.1.1 = 1 := congrArg Prod.snd hz
  have zR : ∀ w, (C.re w).zz * (C.re w).zz = 1 := fun w => by
    rcases ((C.re w).ker ((C.re w).zz * (C.re w).zz)).1 (by simp [realMetaplectic_proj_center_eq_one]) with e | e
    · exact e
    · rw [mul_eq_left.1 e, mul_one]
  constructor
  · refine Prod.ext (Prod.ext (funext fun w => ?_) (funext fun v => ?_))
      (Subtype.ext (Prod.ext ?_ (funext fun v => ?_)))
    · rcases h1 w with e | e <;> simp [e, (C.re w).central]
    · rcases h2 v with e | e <;> simp [e, (C.fin v).central]
    · simp [h4]
    · rcases h3 v with e | e <;> simp [e, (M v).central]
  · refine Prod.ext (Prod.ext (funext fun w => ?_) (funext fun v => ?_))
      (Subtype.ext (Prod.ext ?_ (funext fun v => ?_)))
    · rcases h1 w with e | e <;> simp [e, zR]
    · rcases h2 v with e | e <;> simp [e, Mp.central_mul_self]
    · simp [h4]
    · rcases h3 v with e | e <;> simp [e, Mp.central_mul_self]
end SymplecticTransfer.GlobalIntertwining
end
end
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace SymplecticTransfer.GlobalIntertwining
open AdelicSymplecticBasics
open AdelicThetaCover
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F] {S0 : Finset (Pl F)} {n : ℕ} {κ : ℝ}
  {ψ : GlobalAddCharacter F S0} {m : SymplecticMeasureData F S0 n} {σ0 : Sigma0 F S0 n κ} {ℒ : LT S0 n} {M : Mps ψ n} {C : SemilocalMetaplecticCovers ψ n}
  {l : LeviMeasureData F S0 n} {ε : AdelicMetaplecticGroup C M → ℂ}
theorem exists_Φ (t : AdelicMetaplecticGroup C M) : ∃ ΦR Φ, IsPureSchwartzTensor Φ ∧ ωA C M ΦR Φ t 0 0 = 1 := by
  obtain ⟨Φ0, h0⟩ := E4.exists_S1 n
  refine ⟨(fun w => (C.re w).ω (t.1.1 w)⁻¹ Φ0, fun v => (C.fin v).ω (t.1.2 v)⁻¹ (integralIndicatorSchwartz n _)),
    fun v => (M v).ω (t⁻¹.2.1.2 v) (integralIndicatorSchwartz n _), ?_, ?_⟩
  · filter_upwards [ω_pure (Φ := fun v => integralIndicatorSchwartz n v.1) (.of_forall fun _ => rfl) t⁻¹] with v h
    rw [h]; rfl
  · have e : ∀ {G V : Type} [Group G] [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ G V) g x,
      ρ g (ρ g⁻¹ x) = x := fun ρ g x => by rw [← Module.End.mul_apply, ← map_mul]; simp
    simp only [ωA, Prod.snd_inv, Subgroup.coe_inv, Pi.inv_apply, e]
    simp [integralIndicatorSchwartz, integralVectorIndicator, h0, ← Pi.zero_def]

variable (C M) in
def R (x y : AdelicMetaplecticGroup C M) : Prop := prH C M x = prH C M y ∧
  ∀ ΦR Φ, IsPureSchwartzTensor Φ → ∀ t, ωA C M ΦR Φ (x * t) 0 0 = ωA C M ΦR Φ (y * t) 0 0
theorem R.refl (x : AdelicMetaplecticGroup C M) : R M C x x := ⟨rfl, fun _ _ _ _ => rfl⟩
theorem R.symm {x y : AdelicMetaplecticGroup C M} (h : R M C x y) : R M C y x := ⟨h.1.symm, fun a b c d => (h.2 a b c d).symm⟩
theorem R.trans {x y z : AdelicMetaplecticGroup C M} (h : R M C x y) (h' : R M C y z) : R M C x z :=
  ⟨h.1.trans h'.1, fun a b c d => (h.2 a b c d).trans (h'.2 a b c d)⟩
theorem R.ex {x y : AdelicMetaplecticGroup C M} (h : R M C x y) : ∃ z, IsKernelSign C M z 1 ∧ x = z * y := by
  obtain ⟨z, e, hz, rfl⟩ := lift_eq h.1
  obtain ⟨a, b, c, d⟩ := exists_Φ y
  have := h.2 a b c 1
  rw [mul_one, mul_one, ωA_Z c hz, d, mul_one] at this
  exact ⟨z, this ▸ hz, rfl⟩
theorem R.mul {x y : AdelicMetaplecticGroup C M} (h : R M C x y) (a b) : R M C (a * x * b) (a * y * b) := by
  obtain ⟨z, hz, rfl⟩ := h.ex
  refine ⟨by simp [metaplecticProjection_mul, hz.1], fun _ _ c t => ?_⟩
  rw [← mul_assoc a, ← (ker_comm hz.1 a).1, mul_assoc z, mul_assoc z, mul_assoc z, ωA_Z c hz, one_mul]
theorem R.ev {x y : AdelicMetaplecticGroup C M} (h : R M C x y) {f : AdelicMetaplecticGroup C M → ℂ} (hf : ∀ z e x, IsKernelSign C M z e → f (z * x) = e * f x)
    (a b) : f (a * x * b) = f (a * y * b) := by
  obtain ⟨z, hz, e⟩ := (h.mul a b).ex
  rw [e, hf _ _ _ hz, one_mul]
theorem ωA_n0 {ΦR Φ} (c : IsPureSchwartzTensor Φ) {u} (hu : u ∈ adelicUnipotentRadicalSp S0 (maximalParabolicWeight n n)) (t : AdelicMetaplecticGroup C M) :
    ωA C M ΦR Φ (nH C M u * t) 0 0 = ωA C M ΦR Φ t 0 0 := by
  obtain ⟨b, b', rfl⟩ := exists_adelicSiegelUnipotent_eq hu
  have h1 : ψ.rr 0 = 1 := by simp [GlobalAddCharacter.rr, GlobalAddCharacter.re]
  have h2 : ψ.af 0 = 1 := by simp [GlobalAddCharacter.af]
  simp [ωA_n c, h1, h2]
end SymplecticTransfer.GlobalIntertwining
end
end
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace SymplecticTransfer.GlobalIntertwining
open AdelicSymplecticBasics
open AdelicThetaCover
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F] {S0 : Finset (Pl F)} {n : ℕ} {κ : ℝ}
  {ψ : GlobalAddCharacter F S0} {m : SymplecticMeasureData F S0 n} {σ0 : Sigma0 F S0 n κ} {ℒ : LT S0 n} {M : Mps ψ n} {C : SemilocalMetaplecticCovers ψ n}
  {l : LeviMeasureData F S0 n} {ε : AdelicMetaplecticGroup C M → ℂ}

theorem gen_left {f : AdelicMetaplecticGroup C M → ℂ} (h : GenFn C M f) (y) : GenFn C M fun x => f (y * x) := by
  obtain ⟨h1, h2, J0, J, a, b, c, d⟩ := h
  refine ⟨fun z e x hz => ?_, fun x => ?_, J0, J, a, b, c, fun k p q r => funext fun x => ?_⟩
  · dsimp only
    rw [← mul_assoc, ← (ker_comm hz.1 y).1, mul_assoc, h1 _ _ _ hz]
  · simpa only [mul_assoc] using h2 (y * x)
  · simpa only [rt, mul_assoc] using congrFun (d k p q r) (y * x)
end SymplecticTransfer.GlobalIntertwining
end
end
