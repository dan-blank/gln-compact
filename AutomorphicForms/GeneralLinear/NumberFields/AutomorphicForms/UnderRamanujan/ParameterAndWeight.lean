import AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.UnderRamanujan.Hypothesis
import AutomorphicForms.GeneralLinear.Assembly.Artin.Exponents
import AutomorphicForms.GeneralLinear.Assembly.Artin.Shifts
import AutomorphicForms.GeneralLinear.Assembly.Artin.UnitarySatakeParameter
import AutomorphicForms.GeneralLinear.Assembly.Artin.EulerFactorTraces
import AutomorphicForms.GeneralLinear.Assembly.Artin.DeterminantTwist
import AutomorphicForms.GeneralLinear.Assembly.Artin.Weight

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix Polynomial
open scoped Classical ComplexConjugate

noncomputable section
namespace GeneralLinearForms.UnderRamanujan
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LanglandsGroupStatements GeneralLinearForms.Main.Top
open GeneralLinearForms.ExactTransfers (HasIsobaricInfinitesimalCharacter₂)

structure Frame0 : Type 1 where
  Z : Type
  [grp : Group Z]
  [top : TopologicalSpace Z]
attribute [instance] Frame0.grp Frame0.top
structure Frame4 : Type 1 extends Frame0 where
  IsFrobenius : Nat.Primes → Z → Prop
  ι : WeilReal →ₜ* Z
  Fr : Nat.Primes → Z
  frob : ∀ p, IsFrobenius p (Fr p)
  completes : ∀ {d : ℕ} (π : Param Z d), ∃ μ, HasShifts (fun w => (π (ι w)).val.trace) μ ∧
    Nonempty (Completion (fun p => (π (Fr p)).val.charpoly.roots) μ)
  RepK : ∀ (E : Type) [Field E] [NumberField E], (Pl E → Multiset ℂ) → Prop
  repQ : ∀ γ, RepK ℚ γ ↔ IsWeaklyAutomorphic γ
  level : ∀ (E : Type) [Field E] [NumberField E], Level E (RepK E)
  congrK : ∀ (E : Type) [Field E] [NumberField E] α β, RepK E α → (∀ᶠ v in cofinite, α v = β v) → RepK E β
  tensorK : ∀ (E : Type) [Field E] [NumberField E] α β, RepK E α → RepK E β → RepK E fun v => tensor (α v) (β v)
  dualK : ∀ (E : Type) [Field E] [NumberField E] α, RepK E α → RepK E fun v => (α v).map (·⁻¹)
  induce : ∀ (E : Type) [Field E] [NumberField E] α (γ : Pl ℚ → Multiset ℂ), RepK E α → (∀ᶠ p : Nat.Primes in cofinite, ∀ w : Pl ℚ, ((p : ℕ) : 𝓞 ℚ) ∈ w.asIdeal → 0 ∉ γ w ∧
    ∀ T : Finset (Pl E), (∀ v, v ∈ T ↔ ((p : ℕ) : 𝓞 E) ∈ v.asIdeal) → ∀ x : ℂ, ((γ w).map fun z => 1 - z * x).prod = ∏ v ∈ T, ((α v).map fun z => 1 - z * x ^ primeDegreeK v).prod) → RepK ℚ γ
  restrict : ∀ (E : Type) [Field E] [NumberField E] α (γ : Pl ℚ → Multiset ℂ), RepK ℚ γ → (∀ᶠ p : Nat.Primes in cofinite, ∀ w : Pl ℚ, ((p : ℕ) : 𝓞 ℚ) ∈ w.asIdeal →
    ∀ v : Pl E, ((p : ℕ) : 𝓞 E) ∈ v.asIdeal → α v = (γ w).map (· ^ primeDegreeK v)) → RepK E α
  character : ∀ (E : Type) [Field E] [NumberField E] (χ : IdeleClassGroup (𝓞 E) E →ₜ* Circle), RepK E fun v => {charAt v χ}
  tg : IsTopologicalGroup Z
  dense : ∀ (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] (γ : Z →ₜ* G) (C : Set G), IsClosed C →
    (∀ᶠ p : Nat.Primes in cofinite, ∀ θ, IsFrobenius p θ → γ θ ∈ C) → ∀ z, γ z ∈ C
  sub : ∀ (E : Type) [Field E] [NumberField E], Subgroup Z
  indexK : ∀ (E : Type) [Field E] [NumberField E], (sub E).index = Module.finrank ℚ E
  Frob : ∀ (E : Type) [Field E] [NumberField E], Pl E → sub E → Prop
  exK : ∀ (E : Type) [Field E] [NumberField E], ∀ᶠ v in cofinite, ∃ u, Frob E v u
  repIff : ∀ (E : Type) [Field E] [NumberField E] α, RepK E α ↔ ∃ (d : ℕ) (ρ : Param (sub E) d), HasEig (Frob E) ρ α
  conj_mem : ∀ (E : Type) [Field E] [NumberField E] g u, g * ι (toWeil u) * g⁻¹ ∈ sub E
  induced : ∀ (E : Type) [Field E] [NumberField E] (d : ℕ) (ρ : Param (sub E) d) α, HasEig (Frob E) ρ α → ∃ (e : ℕ) (σ : Param Z e),
    (∀ z, (σ z).val.charpoly.roots.sum = inducedClassFunction (fun u => (ρ u).val.charpoly.roots.sum) z) ∧ ∀ᶠ p : Nat.Primes in cofinite, ∀ θ, IsFrobenius p θ →
      ∀ T : Finset (Pl E), (∀ v, v ∈ T ↔ ((p : ℕ) : 𝓞 E) ∈ v.asIdeal) → ∀ x : ℂ,
        ((σ θ).val.charpoly.roots.map fun z => 1 - z * x).prod = ∏ v ∈ T, ((α v).map fun z => 1 - z * x ^ primeDegreeK v).prod
  prime : ∀ᶠ p : Nat.Primes in cofinite, ∀ θ, IsFrobenius p θ →
    ∃ v : Pl ℚ, ((p : ℕ) : 𝓞 ℚ) ∈ v.asIdeal ∧ ∃ u : sub ℚ, u.val = θ ^ primeDegree v ∧ Frob ℚ v u

theorem auxiliary_parameter_step_holds : Mns := dirichletMeanRulesImplication_holds s_chr
theorem degs : Degs := s_deg auxiliary_parameter_step_holds
theorem was : Was := cuspidalSumRulesImplication_holds auxiliary_parameter_step_holds s_chr
theorem indM : InducedDirichletMeans := inducedMeansImplication_holds auxiliary_parameter_step_holds degs
theorem waP : WaP := distinctTwistsImplication_holds auxiliary_parameter_step_holds s_chr was
theorem spl : TemperedAndSplit := s_split s_uni auxiliary_parameter_step_holds degs s_dec.2 (s_ad s_dec.1 s_dec.2) (s_abel auxiliary_parameter_step_holds degs)

variable [RamH]

end GeneralLinearForms.UnderRamanujan
