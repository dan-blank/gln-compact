import ArtinConjecture.GaloisFields.Statements.AutomorphicForms.LocalGodementJacquet
import ArtinConjecture.GaloisFields.Statements.WeilRepresentation.Defs
import ArtinConjecture.GaloisFields.LFunctions.LocalConstants.ArtinRestriction
set_option autoImplicit false
open MeasureTheory Matrix Complex Topology Filter
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.ZetaGammaFactorProduct
open LocalCorrespondence
variable {x : LF} {n : ℕ}

theorem ker_open (χ : x.Kˣ →* ℂˣ) (hχ : Continuous χ) : IsOpen {z | χ z = 1} := by
  have hH : ((χ.ker : Subgroup _) : Set _) ∈ 𝓝 (1 : x.Kˣ) := by
    have hU : {z : x.Kˣ | ‖(χ z : ℂ) - 1‖ < 1 / 2} ∈ 𝓝 1 := by
      refine IsOpen.mem_nhds ?_ (by simp)
      exact isOpen_lt ((Units.continuous_val.comp hχ).sub continuous_const).norm continuous_const
    rw [Units.isEmbedding_val₀.isInducing.nhds_eq_comap] at hU
    obtain ⟨t, ht, hts⟩ := Filter.mem_comap.1 hU
    rw [Valued.mem_nhds] at ht
    obtain ⟨γ, hγ⟩ := ht
    set R := (Valued.v (R := x.K)).restrict with hR
    have hm0 : (0 : _) < min γ.1 1 := lt_min (zero_lt_iff.2 γ.ne_zero) zero_lt_one
    let S : Set x.K := {y | R (y - 1) < min γ.1 1}
    have hS1 : ∀ y ∈ S, R y = 1 := fun y hy => by
      have h : R (y - 1) < R 1 := by rw [map_one]; exact hy.trans_le (min_le_right _ _)
      have := Valuation.map_add_eq_of_lt_right R h
      rwa [sub_add_cancel, map_one] at this
    have hSp : ∀ y ∈ S, ∀ j : ℕ, y ^ j ∈ S := fun y hy j => by
      induction j with
      | zero => show R (y ^ 0 - 1) < _; rw [pow_zero, sub_self, map_zero]; exact hm0
      | succ j ih =>
        show R (y ^ (j + 1) - 1) < _
        have e : y ^ (j + 1) - 1 = y * (y ^ j - 1) + (y - 1) := by ring
        rw [e]
        refine (Valuation.map_add R _ _).trans_lt (max_lt ?_ hy)
        rw [map_mul, hS1 y hy, one_mul]; exact ih
    have hSo : IsOpen S := (Valued.isOpen_ball x.K (min γ.1 1)).preimage
      (continuous_id.sub continuous_const)
    have hSt : S ⊆ t := fun y hy => hγ (by
      show R (y - ((1 : x.Kˣ) : x.K)) < γ.1
      rw [Units.val_one]; exact lt_of_lt_of_le hy (min_le_left _ _))
    refine Filter.mem_of_superset ((hSo.preimage Units.continuous_val).mem_nhds (by
      show R ((1 : x.K) - 1) < _; rw [sub_self, map_zero]; exact hm0)) fun z hz => ?_
    rw [SetLike.mem_coe, MonoidHom.mem_ker]
    refine Units.ext (ArtinGaloisProofs.e_loc3.no_small (R := ℂ) _ fun j => ?_)
    have hzj : z ^ j ∈ Units.val ⁻¹' t := by
      show ((z ^ j : x.Kˣ) : x.K) ∈ t
      rw [Units.val_pow_eq_pow_val]; exact hSt (hSp _ hz j)
    have := hts hzj
    simp only [Set.mem_ofPred_eq, map_pow, Units.val_pow_eq_pow_val] at this
    exact this.le
  exact Subgroup.isOpen_of_mem_nhds _ hH

end ArtinGaloisProofs.ZetaGammaFactorProduct
