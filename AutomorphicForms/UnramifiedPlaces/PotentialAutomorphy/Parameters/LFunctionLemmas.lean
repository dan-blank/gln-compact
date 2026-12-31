import AutomorphicForms.UnramifiedPlaces.PotentialAutomorphy.Assembly.Statements
import AutomorphicForms.GeneralLinear.NumberFields.LFunctions.ParameterConductorBound.NumberFieldSteps
import AutomorphicForms.GeneralLinear.NumberFields.LFunctions.ParameterConductorBound.Meromorphy
import AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.CompactGroupLifts.SlicesOverRationals
import AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.CompactGroupLifts.SlicesOverNumberField
import AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.CompactGroupLifts.LocalFactorComparison
import AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.CompactGroupLifts.InverseRoots
import AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.CompactGroupLifts.InverseRootsTwistInduction
import AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.CompactGroupLifts.ReflectedOrders
import AutomorphicForms.GeneralLinear.NumberFields.LFunctions.ParameterConductorBound.RationalCaseFromSteps
import AutomorphicForms.GeneralLinear.NumberFields.LFunctions.ParameterConductorBound.InverseRoots
import AutomorphicForms.GeneralLinear.NumberFields.LFunctions.ParameterConductorBound.ExplicitFormula
import AutomorphicForms.GeneralLinear.NumberFields.LFunctions.ParameterConductorBound.EntireFunction
import AutomorphicForms.GeneralLinear.NumberFields.LFunctions.ParameterConductorBound.SumsAndTwists
import AutomorphicForms.GeneralLinear.NumberFields.LFunctions.ParameterConductorBound.SpectraSumsTwists
import AutomorphicForms.GeneralLinear.NumberFields.LFunctions.ParameterConductorBound.Positivity
import AutomorphicForms.GeneralLinear.NumberFields.LFunctions.ParameterConductorBound.EulerProductSize
import AutomorphicForms.GeneralLinear.NumberFields.LFunctions.ParameterConductorBound.AnalyticConductorRatio
import AutomorphicForms.GeneralLinear.Assembly.Towers.Decomposition
import AutomorphicForms.GeneralLinear.Assembly.Lifts.UnitaryDiagonalisation
import AutomorphicForms.GeneralLinear.Assembly.Exponents.Unitarity
import GaussianModel.SteinbergRankThree.Automorphic.GL3.Motives.InducedCharacters

open NumberField Filter Complex RamanujanSelberg Matrix
open GaussianFoundations GaussianFoundations.Integers LanglandsGroupTheory
open Automorphic (IsChar ind)

noncomputable section
namespace UnramifiedPlaces.PotentialAutomorphy.ParameterLFunctionLemmas
open GeneralLinearForms GeneralLinearForms.B GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LanglandsGroupStatements GeneralLinearForms.Local GeneralLinearForms.Main.Top
open GeneralLinearForms.LanglandsGroupStatements.FunctorialLifts₂ (ps)

theorem hasRoots {k : Type} [Field k] [NumberField k] (api : LocalRootRules k) (f : Form k) (β) (e : Eigen f) (h : Arcs.HasRoots f β) : IsWeaklyAutomorphic (FunctorialLifts₂.sat f) ∧ lr (FunctorialLifts₂.sat f) = β := by
  have := s_Ra_adelesLocallyCompact k
  have H : Has ⟨1, fun _ => f, 0⟩ (FunctorialLifts₂.sat f) := ⟨fun _ => rfl, e.mono fun v hv => ⟨fun _ => FunctorialLifts₂.sat f v, fun _ => FunctorialLifts₂.HasSatakeParameterAt.sat hv, by simp⟩⟩
  refine ⟨(api.sat _ _ H).1, funext fun v => ?_⟩
  obtain ⟨h0, o, ho, hc⟩ := h v
  refine api.eq _ _ _ ⟨_, fun _ => o, H, fun _ => ho, fun z => ?_⟩
  rcases eq_or_ne z 0 with rfl | z0
  · simpa using h0
  have hq : 1 < q v := one_lt_two.trans_le ((numberFieldPlaces_residueCard_holds k).1 v)
  have e1 : SatakeSystemBackground.ht v z < 1 / 2 ↔ ‖z‖ ^ 2 < q v := by
    rw [SatakeSystemBackground.ht, div_lt_iff₀ (Real.log_pos hq), ← Real.log_lt_log_iff (pow_pos (norm_pos_iff.2 z0) 2) (by linarith), Real.log_pow]
    push_cast; constructor <;> intro <;> linarith
  obtain ⟨a, b⟩ := s_WhittakerRays_St_o1 k v f o e ho z z0
  rw [hc z z0]
  simp only [Finset.univ_unique, Finset.sum_singleton, ne_eq, z0, not_false_eq_true, true_and]
  split_ifs with l
  · have := mt b (e1.2 l).not_gt
    omega
  · have := mt (fun h => e1.1 (s_WhittakerRays_St_half k v f z (a.1 h))) l
    omega

theorem exact (U : Main.Unramified ℚ) {Z : Flow} {θ X} {A : C(Z, ℂ) → LFunctionData} (an : Analytic θ X A) {d} {ψ : C(Z, ℂ)} (c : IsChar d ψ) {γ} (wa : IsWeaklyAutomorphic γ) (m : HasFrobeniusEigenvalues₂ θ ψ γ) :
    ∀ p (j : ℕ+), (X p).E j ψ = sm (lr γ) p j := by
  refine s_cmp s_refl (s_lr ℚ U) _ _ wa ?_ ?_
  · simpa only [an.terms _ ψ c] using deligneSerrePremise_holds _ _ (an.ok _ ψ c)
  · filter_upwards [an.const _ ψ c, m] with p h1 h2 j
    rw [← h2, (X p).smul (ψ := 1) fun u hu => (h1 j u hu).trans (mul_one _).symm, an.one, mul_one]

theorem isChar_of_irr {Z : Flow} {n} {φ : C(Z, ℂ)} (h : IsIrr n φ) : 1 ≤ n ∧ IsChar n φ :=
  let ⟨ρ, s, e⟩ := h; ⟨s.1, Automorphic.isChar_iff.2 ⟨ρ.toMonoidHom, ρ.continuous, fun g => (e g).symm⟩⟩

theorem one_of_sig (sig : St_sig) : One := one_of s_roots sig s_obeys s_xi s_closed s_spec s_zeros (s_ratio s_euler) s_pos

theorem exists_character_matching_parameter {L : Lin} [World L] [Large L] {Θ : Theta L} {Z : Flow} {N : Cover Θ Z} (Λ : Labels N ℚ) {d} (σ : Param Λ.group d) {γ : Sys ℚ}
    (hγ : ∀ᶠ v in cofinite, ∀ u, Λ.IsFrob v u → (σ u).val.charpoly.roots = γ v) :
    ∃ ψ : C(Z, ℂ), IsChar d ψ ∧ (Schur σ → IsIrr d ψ) ∧ (∀ u : Λ.group, ψ u = (σ u).val.trace) ∧ (∀ z, z ∈ Λ.group) ∧ HasFrobeniusEigenvalues₂ (frob N) ψ γ := by
  have top : ∀ z, z ∈ Λ.group := fun z => by rw [Subgroup.index_eq_one.1 (Λ.index.trans (Module.finrank_self ℚ))]; trivial
  let i : Z →ₜ* Λ.group := ⟨(MonoidHom.id Z).codRestrict _ top, continuous_id.subtype_mk _⟩
  let ψ : C(Z, ℂ) := ⟨fun z => (σ (i z)).val.trace, (continuous_subtype_val.comp (σ.continuous.comp i.continuous)).matrix_trace⟩
  obtain ⟨e, he⟩ := Cmp.rat_places
  have fr : ∀ᶠ v in cofinite, Λ.IsFrob v (i (frob N (e v))) := by
    filter_upwards [e.injective.tendsto_cofinite.eventually Λ.eventually_prime] with v h
    obtain ⟨w, hw, dv, u, hu, h'⟩ := h _ (isFrobenius_frob N _)
    obtain ⟨e', he'⟩ := rational_places_aux_one
    obtain ⟨l, rfl⟩ := e'.surjective w
    have : (l : ℕ) = e v := (Nat.prime_dvd_prime_iff_eq l.2 (e v).2).1 (((he' l).2 _).1.1 (Maass.Legs.mem_primesAbove.1 hw))
    obtain rfl : e' l = v := e.injective (Subtype.ext (by have t := (he (e' l)).1; rw [q, (he' l).1, this] at t; exact_mod_cast t.symm))
    rw [Nat.dvd_one.1 ((dv 1).1 (top _)), pow_one] at hu
    exact (Subtype.ext hu : u = i _) ▸ h'
  refine ⟨ψ, Automorphic.isChar_iff.2 ⟨(σ.comp i).toMonoidHom, (σ.comp i).continuous, fun _ => rfl⟩,
    fun s => ⟨σ.comp i, ⟨s.1, fun M h => s.2 M fun g => h g.1⟩, fun _ => rfl⟩, fun _ => rfl, top, ?_⟩
  filter_upwards [e.symm.injective.tendsto_cofinite.eventually (fr.and hγ)] with p ⟨a, b⟩ j
  obtain ⟨v, rfl⟩ := e.surjective p
  rw [e.symm_apply_apply] at a b
  rw [(he v).2, ← b _ a, FunctorialLifts₂.ps, uni_pow, ← map_pow, ← map_pow]; rfl

theorem eventuallyEq_of_matching_same_function {Z : Flow} {θ : Nat.Primes → Z} {ψ : C(Z, ℂ)} {γ δ : Sys ℚ} (h : HasFrobeniusEigenvalues₂ θ ψ γ) (h' : HasFrobeniusEigenvalues₂ θ ψ δ) (g0 : ∀ᶠ v in cofinite, 0 ∉ γ v) (d0 : ∀ᶠ v in cofinite, 0 ∉ δ v) :
    γ =ᶠ[cofinite] δ := by
  obtain ⟨e, he⟩ := Cmp.rat_places
  filter_upwards [e.injective.tendsto_cofinite.eventually h, e.injective.tendsto_cofinite.eventually h', g0, d0] with v a b c d
  refine vandermonde_moment_uniqueness.2 _ _ (fun z => (Multiset.mem_add.1 z).elim c d) fun j hj => ?_
  have t := (a ⟨j, hj⟩).symm.trans (b ⟨j, hj⟩)
  rw [(he v).2, (he v).2] at t
  exact t

end UnramifiedPlaces.PotentialAutomorphy.ParameterLFunctionLemmas
