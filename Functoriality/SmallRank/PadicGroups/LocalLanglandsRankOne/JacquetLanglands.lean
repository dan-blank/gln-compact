import Functoriality.SmallRank.AutomorphicForms.RankOne.Defs
import Functoriality.SmallRank.TraceFormula.UnitaryComparison.HighestWeightVectors
import Functoriality.SmallRank.PadicGroups.DivisionAlgebraRepresentations.TameCharacters
import Functoriality.SmallRank.PadicGroups.LocalLanglands.GaloisTransport
import Functoriality.SmallRank.PadicGroups.ZelevinskyClassification.DualQuotients
import Functoriality.SmallRank.AutomorphicForms.CuspidalBasics.CentralCharacter
section
open scoped NumberField TensorProduct Matrix Topology Classical
open IsDedekindDomain NumberField AutomorphyLiftingStatement MeasureTheory DefiniteUnitaryGroup Filter Matrix Polynomial AutomorphicRepresentationsGL
open AutomorphicComparison (Rp GLv)
open WeilDeligneTheory (Mat)
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace LocalCoefficients.Loc
variable {E : Type} [Field E] [NumberField E] {w : Pl E} {χ : (Ew E w)ˣ →* ℂˣ}
abbrev chE (χ : (Ew E w)ˣ →* ℂˣ) : Rp (GLv (Fin 1) w) := twC (triv _) (χ.comp GeneralLinearGroup.det)
theorem nh (k : Continuous χ) : ∀ᶠ g : GLv (Fin 1) w in 𝓝 1, χ (GeneralLinearGroup.det g) = 1 :=
  (AutomorphicRepresentationsGL.Loc.char_open (χ.comp GeneralLinearGroup.det) (k.comp GeneralLinearGroup.continuous_det)).mono fun _ hg => Units.ext hg
theorem nK (k : Continuous χ) {g} (hg : g ∈ SymplecticTransfer.IntegralGLSubgroup w (Fin 1)) : ‖(χ (GeneralLinearGroup.det g) : ℂ)‖ = 1 := by
  obtain ⟨C, hC⟩ := SymplecticTransfer.integralGLSubgroup_compact.exists_bound_of_continuousOn (f := fun g : GLv (Fin 1) w => (χ (GeneralLinearGroup.det g) : ℂ))
    (Units.continuous_val.comp (k.comp GeneralLinearGroup.continuous_det)).continuousOn
  have a : ∀ g ∈ SymplecticTransfer.IntegralGLSubgroup w (Fin 1), ‖(χ (GeneralLinearGroup.det g) : ℂ)‖ ≤ 1 := fun g hg => le_of_not_gt fun l => by
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt C l
    exact hn.not_ge (by simpa using hC _ (pow_mem hg n))
  refine (a g hg).antisymm ?_
  have := a _ (inv_mem hg)
  rwa [map_inv, map_inv, Units.val_inv_eq_inv_val, norm_inv, inv_le_one₀ (norm_pos_iff.2 (Units.ne_zero _))] at this
theorem good_chE (k : Continuous χ) : (chE χ).Good :=
  ⟨LocalHarmonicAnalysis.Jac.smooth_iff.2 fun y => (nh k).mono fun g e => by
    show (χ (GeneralLinearGroup.det g) : ℂ) • y = y
    rw [e, Units.val_one, one_smul],
  LocalHarmonicAnalysis.Jac.irr_tw ⟨(inferInstance : Nontrivial ℂ), fun W _ => (eq_bot_or_eq_top (α := Submodule ℂ ℂ) W)⟩⟩
theorem hasChar_chE (k : Continuous χ) (g) : HasChar (chE χ) g (χ (GeneralLinearGroup.det g)) := ⟨_, nh k, fun J _ _ s => by
  have : FiniteDimensional ℂ (chE χ).Y := inferInstanceAs (FiniteDimensional ℂ ℂ)
  refine ⟨inferInstance, (χ (GeneralLinearGroup.det g) : ℂ) • 1, ?_, fun y => ?_⟩
  · have : Representation.invariants ((chE χ).π.comp J.subtype) = ⊤ := top_unique fun y _ j => by
      show (χ (GeneralLinearGroup.det j.1) : ℂ) • y = y
      rw [show χ (GeneralLinearGroup.det j.1) = 1 from s j.2, Units.val_one, one_smul]
    rw [map_smul, LinearMap.trace_one, this, finrank_top, show Module.finrank ℂ (chE χ).Y = 1 from Module.finrank_self ℂ]
    simp
  · exact (sub_self (_ : (chE χ).Y)).symm ▸ zero_mem _⟩
abbrev fD (D : Type) [Ring D] [Algebra (Ew E w) D] : (Ew E w)ˣ →* Dˣ := Units.map (algebraMap (Ew E w) D).toMonoidHom
theorem match_iff {D : Type} [Ring D] [Algebra (Ew E w) D] [FiniteDimensional (Ew E w) D] [Nontrivial D]
    (hd : Module.finrank (Ew E w) D = 1) (sf : Function.Surjective (fD (w := w) D)) (g : GLv (Fin 1) w) (g' : Dˣ) :
    Match g g' ↔ g' = fD D (GeneralLinearGroup.det g) := by
    obtain ⟨a, rfl⟩ := sf g'
    have e1 : g.val.charpoly = X - C (g.val.det) := by simp [charpoly, det_fin_one]
    have e2 : (LinearMap.mulLeft (Ew E w) (fD D a : D)).charpoly = X - C a.val := by
      rw [show LinearMap.mulLeft (Ew E w) (fD D a : D) = algebraMap _ _ a.val from LinearMap.ext fun y => by simp [fD, Algebra.smul_def],
        ← LinearMap.charpoly_toMatrix _ (Module.finBasisOfFinrankEq _ _ hd)]
      simp [charpoly, det_fin_one, Algebra.algebraMap_eq_smul_one, LinearMap.toMatrix_apply]
    rw [Match, IsPrd, e1, e2, pow_one]
    refine ⟨fun h => congrArg (fD D) (Units.ext (C_injective (sub_right_injective h.2.2)).symm), fun h => ⟨separable_X_sub_C, monic_X_sub_C _, ?_⟩⟩
    rw [show a.val = g.val.det from (algebraMap (Ew E w) D).injective (congrArg Units.val h)]
end LocalCoefficients.Loc
end
end
