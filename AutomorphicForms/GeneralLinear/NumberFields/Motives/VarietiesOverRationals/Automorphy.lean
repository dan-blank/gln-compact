import AutomorphicForms.GeneralLinear.NumberFields.Motives.VarietiesOverRationals.Steps
import AutomorphicForms.GeneralLinear.NumberFields.Statements.Conjunction.FivePartsStatement
import AutomorphicForms.GeneralLinear.NumberFields.Assembly.Frames.BaseChangeFrame
import AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.Towers.Induction
import AutomorphicForms.GeneralLinear.Assembly.Theorems.RationalField
import AutomorphicForms.GeneralLinear.Assembly.Towers.DirichletMeans
import AutomorphicForms.GeneralLinear.Assembly.Towers.DegreeOnePlaces
import AutomorphicForms.GeneralLinear.Assembly.Towers.IdeleClassCharacters
import AutomorphicForms.GeneralLinear.Assembly.Towers.CuspidalSums
import AutomorphicForms.GeneralLinear.Assembly.Towers.InducedMeans
import AutomorphicForms.GeneralLinear.Assembly.Towers.DistinctTwists
import AutomorphicForms.GeneralLinear.Assembly.Towers.Averaging
import AutomorphicForms.GeneralLinear.Assembly.Towers.FundamentalUnits
import AutomorphicForms.GeneralLinear.Assembly.Towers.Family
import AutomorphicForms.GeneralLinear.Assembly.Towers.PowerSums
import AutomorphicForms.GeneralLinear.Assembly.Towers.Uniqueness
import AutomorphicForms.GeneralLinear.Assembly.Towers.GaloisConjugates
import AutomorphicForms.GeneralLinear.Assembly.Towers.Matching
import AutomorphicForms.GeneralLinear.Assembly.Towers.WeakTransfers
import AutomorphicForms.GeneralLinear.Assembly.Towers.Decomposition
import AutomorphicForms.GeneralLinear.Assembly.Towers.Adjoint
import AutomorphicForms.GeneralLinear.Assembly.Towers.AbelMeans
import AutomorphicForms.GeneralLinear.Assembly.Towers.SplitPlaces
import AutomorphicForms.GeneralLinear.Assembly.Towers.RationalRepresentations
import AutomorphicForms.GeneralLinear.Assembly.Towers.RootProducts
import AutomorphicForms.GeneralLinear.Assembly.Towers.Eigenforms
import AutomorphicForms.GeneralLinear.Assembly.Towers.GaussianField
import AutomorphicForms.GeneralLinear.Assembly.Towers.Conclusion
import AutomorphicForms.GeneralLinear.Assembly.Lifts.Automorphy
import AutomorphicForms.GeneralLinear.NumberFields.GaloisRepresentations.ArtinType.Main
import AutomorphicForms.GeneralLinear.NumberFields.LFunctions.RiemannHypothesis.GrandRiemannHypothesis
import AutomorphicForms.GeneralLinear.Assembly.Theorems.AllNumberFields

open NumberField Filter RamanujanSelberg

noncomputable section
namespace GeneralLinearForms.Link
open GeneralLinearForms.SatakeSystemBackground LanglandsGroupStatements GeneralLinearForms.Main.Top GeneralLinearForms.Proofs₂
namespace V
variable {K : Type} [Field K] [NumberField K]

def IsSumOfCuspidalSatake (a : Pl K → Multiset ℂ) : Prop := ∃ (ι : Type) (_ : Fintype ι) (f : ι → Form K), ∀ᶠ v in cofinite, ∃ b : ι → Multiset ℂ, (∀ i, Sat v (f i).φ (b i)) ∧ a v = ∑ i, b i

theorem IsSumOfCuspidalSatake.auto {a : Pl K → Multiset ℂ} (F : Frame) (ev : Main.Everywhere K) (c1 : C1 ℚ K) : IsSumOfCuspidalSatake a → IsAutomorphic a := by
  rintro ⟨ι, _, f, h⟩
  let e := (Fintype.equivFin ι).symm
  let Y : RealIsobaricSum K := ⟨_, f ∘ e, 0⟩
  have y : ∀ᶠ v in cofinite, Y.HasIsobaricSatakeParameters v (a v) ∧ ∀ z ∈ a v, ‖z‖ = 1 := h.mono fun v ⟨b, h, k⟩ => ⟨⟨b ∘ e, fun i => h _, by simp [Y, k, e.sum_comp]⟩, fun z hz => by
    obtain ⟨i, -, hz⟩ := Multiset.mem_sum.1 (k ▸ hz)
    exact G.ur ev _ v _ (h i) z hz⟩
  have s : ∀ v ∉ (eventually_cofinite.1 y).toFinset, Y.HasIsobaricSatakeParameters v (a v) ∧ ∀ z ∈ a v, ‖z‖ = 1 := fun v hv => not_not.1 fun z => hv ((Set.Finite.mem_toFinset _).2 z)
  exact ⟨Y, _, fun _ => rfl, fun _ => ev.1 _, fun v hv => (s v hv).1, G.isob' F ev c1 (fun _ => rfl) (fun v hv => (s v hv).2) (y.mono fun _ h => h.1)⟩

theorem AllVarieties.mono {P Q : (ℕ → Multiset ℂ) → Prop} (h : AllVarieties P) (k : ∀ a, P a → Q a) : AllVarieties Q :=
  fun d c S s => ⟨(h d c S s).1, fun N α x j l => k _ ((h d c S s).2 N α x j l)⟩

section
variable {L : GaussianFoundations.Lin} [GaussianFoundations.World L] {Θ : GaussianFoundations.Integers.Theta L} {Z : GaussianFoundations.Flow} {N : GaussianFoundations.Integers.Cover Θ Z} {a : ℕ → Multiset ℂ}

theorem IsRep.represents (Λ : LanglandsGroupTheory.Labels N ℚ) : IsRep N a → LanglandsGroupTheory.Represents Θ fun v : Pl ℚ => a (Ideal.absNorm v.asIdeal) := by
  rintro ⟨m, π, h⟩
  obtain ⟨e, he⟩ := rational_places_aux_one
  refine ⟨Z, N, Λ, m, π.comp ⟨Λ.group.subtype, continuous_subtype_val⟩, (e.symm.injective.tendsto_cofinite.eventually h).mono fun v h u ⟨_, p, θ, hp, hθ, hu⟩ => ?_⟩
  obtain ⟨p', rfl⟩ := e.surjective v
  obtain rfl : p' = p := Subtype.ext ((Nat.prime_dvd_prime_iff_eq p'.2 p.2).1 (((he p').2 p).1.1 (Maass.Legs.mem_primesAbove.1 hp)))
  rw [show LanglandsGroupTheory.primeDegree (e p') = primeDegree (e p') from rfl, primeDegree, (he p').1, ArithmeticFunction.cardFactors_apply_prime p'.2, pow_one] at hu
  rw [e.symm_apply_apply] at h
  change (π u).val.charpoly.roots = a _
  rw [(he p').1, ← h θ hθ, ← hu]

theorem IsRep.completion {ι} (hι : FiniteCoverTheory.IsInfinite N ι) : IsRep N a → HasCompletion a := by
  rintro ⟨m, π, h⟩
  obtain ⟨Fr, hFr, hc⟩ := hι
  obtain ⟨μ, s, ⟨c⟩⟩ := hc.out π
  refine ⟨_, _, μ, h.mono fun p h => h _ (hFr p), fun p => ⟨?_, s_uni _ _⟩, hasShifts s, ⟨Link.completion c⟩⟩
  rw [uni_card]
  change (π (ι 1)).val.trace = _
  simp

end

theorem completions (C : Core) : AllVarieties HasCompletion := by
  obtain ⟨L, _, _, Θ, Z, N, hE, -, h⟩ := C
  obtain ⟨ι, hι⟩ := FiniteCoverTheory.Main.setting.infinite N hE
  exact AllVarieties.mono h fun _ => IsRep.completion hι

end V

end GeneralLinearForms.Link
