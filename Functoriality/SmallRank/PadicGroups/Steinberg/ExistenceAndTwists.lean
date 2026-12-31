import Functoriality.SmallRank.PadicGroups.Steinberg.JacquetFiltration
import Functoriality.SmallRank.AutomorphicForms.DefiniteUnitaryGroups.AlgebraicFormsDefs
import Functoriality.SmallRank.PadicGroups.ZelevinskyClassification.DualQuotients
import Functoriality.SmallRank.AutomorphicForms.DefiniteUnitaryGroups.UnitaryGroupDefs
open NumberField IsDedekindDomain Matrix Filter Topology MeasureTheory Polynomial
open scoped Pointwise NNReal TensorProduct
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace LocalCoefficients.SteinbergJacquetFiltration
open SymplecticTransfer AdelicSymplecticBasics SymplecticTransfer.LB LocalHarmonicAnalysis LocalHarmonicAnalysis.Jac LocalHarmonicAnalysis.SquareIntegrableExponents AutomorphicRepresentationsGL AutomorphicRepresentationsGL.Red
open AutomorphicComparison (Rp GLv ParabolicInducedSpace Quo)
variable {F : Type} [Field F] [NumberField F] {v : Pl F} {n : ℕ}
open Classical
theorem hasChar_tw {H : Type} [Group H] [TopologicalSpace H] {σ : Rp H} {g c} {ω : H →* ℂˣ} (h : DefiniteUnitaryGroup.HasChar σ g c)
    (hω : ∀ᶠ j in 𝓝 (1 : H), ω j = 1) : DefiniteUnitaryGroup.HasChar (twC σ ω) g (ω g * c) := by
  obtain ⟨N, hN, h⟩ := h
  refine ⟨_, inter_mem hN hω, fun J a b s => ?_⟩
  have e : ∀ j ∈ J, ∀ y, (twC σ ω).π j y = σ.π j y := fun j hj y => by
    show (ω j : ℂ) • σ.π j y = _
    rw [show ω j = 1 from (s hj).2]; simp
  suffices k : ∀ Y : Submodule ℂ σ.Y, Y = Representation.invariants (σ.π.comp J.subtype) → FiniteDimensional ℂ Y ∧
      ∃ T : Module.End ℂ Y, LinearMap.trace ℂ _ T = _ ∧ ∀ x, (T x : σ.Y) - (ω g : ℂ) • σ.π g x ∈
        Submodule.span ℂ {z | ∃ k ∈ J, ∃ y, z = (twC σ ω).π k y - y} from
    k _ (Submodule.ext fun x => forall_congr' fun j => by
      show (twC σ ω).π j x = x ↔ σ.π j x = x
      rw [e j j.2])
  rintro _ rfl
  obtain ⟨p, T, q, r⟩ := h J a b fun j hj => (s hj).1
  refine ⟨p, (ω g : ℂ) • T, by rw [map_smul, q]; rfl, fun x => ?_⟩
  rw [LinearMap.smul_apply, Submodule.coe_smul, ← smul_sub]
  refine Submodule.smul_mem _ _ (Submodule.span_mono ?_ (r x))
  rintro _ ⟨k, hk, y, rfl⟩
  exact ⟨k, hk, y, by rw [e k hk]⟩
variable {χ : (Fv F v)ˣ →* ℂˣ} {ρ : Rp (GG v n)}
theorem nh (k : Continuous χ) : ∀ᶠ g : GG v n in 𝓝 1, (χ.comp GeneralLinearGroup.det) g = 1 :=
  (AutomorphicRepresentationsGL.Loc.char_open (χ.comp GeneralLinearGroup.det) (k.comp GeneralLinearGroup.continuous_det)).mono fun _ hg => Units.ext hg
theorem good_twist_det (h : ρ.Good) (c : Continuous χ) : (twC ρ (χ.comp GeneralLinearGroup.det)).Good := by
  refine ⟨Jac.smooth_iff.2 fun y => ?_, irr_tw h.2⟩
  filter_upwards [Jac.smooth_iff.1 h.1 y, nh c] with g a b
  show (((χ.comp GeneralLinearGroup.det) g : ℂ) • ρ.π g) y = y
  simp [a, b]
end LocalCoefficients.SteinbergJacquetFiltration
