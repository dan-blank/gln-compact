import Functoriality.SmallRank.GaloisRepresentations.DworkMonodromyAllRanks.BigImage
import Functoriality.SmallRank.GaloisRepresentations.FontaineMazurAllRanks.Hypotheses
import Functoriality.SmallRank.GaloisRepresentations.DeterminantClassesAllRanks.Statement
import Functoriality.SmallRank.GaloisRepresentations.FontaineMazurPrimeRank.CurveStepStatement

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing

noncomputable section
namespace DworkFamily.DworkMonodromyAllRanks.GoursatStructureAnyRank
open PolarisedDeformation DworkFamily DworkFamily.F DworkFamily.C.InnerActionGeometricSubgroup

lemma mem_groupZero_of_geometric {N n u : ℕ} (hP : IsDworkParameterAnyRank N n u) (g : GK) (hg : Geo g) : ScalesParameterByRootOfUnity N n u g := by
  refine ⟨1, 1, 1, hg.1, ⟨0, hP.np.pos, by simp⟩, ?_, one_pow _, ?_⟩
  · intro z _
    have : (1 : ZMod N).val = 1 := ZMod.val_one'' (by have := hP.three; omega)
    rw [this, pow_one]
    rfl
  · rw [hg.2]
    simp [kc]

theorem goursat_structure_of_detClass_trivial {N n u p l q : ℕ} [Fact p.Prime] [Fact l.Prime] {jp : Qb →+* Ql p} {jl : Qb →+* Ql l}
    {Jp : Jac p jp} {Jl : Jac l jl} {Fp : Fam N n u p jp Jp} {Fl : Fam N n u l jl Jl}
    (hP : IsDworkParameterAnyRank N n u) (hq0 : q ≠ 0) (Xp : GL (Fin n) (kl p)) (Xl : GL (Fin n) (kl l))
    (h1 : ∀ g, ScalesParameterByRootOfUnity N n u g → ∃ c : (kl p)ˣ, DworkFamily.M.HasFrobeniusFixedEntries q (c • (Xp * Fp.rhob g * Xp⁻¹)))
    (h3 : ∀ h : GL (Fin n) (kl l), DworkFamily.M.HasFrobeniusFixedEntries l h → h.val.det = 1 → ∃ g, Geo g ∧ Fl.rhob g = Xl⁻¹ * h * Xl)
    (h4₀ : ∀ h : GL (Fin n) (kl p), DworkFamily.M.HasFrobeniusFixedEntries q h → (∃ a : kl p, a ^ q = a ∧ a ^ n = h.val.det) →
      ∃ g, Geo g ∧ (∃ c : (kl p)ˣ, Xp * Fp.rhob g * Xp⁻¹ = c • h) ∧ ∃ c' : (kl l)ˣ, Fl.rhob g = c' • 1)
    (hgeo : ∀ g, Geo g → ∀ c : (kl p)ˣ, DworkFamily.M.HasFrobeniusFixedEntries q (c • (Xp * Fp.rhob g * Xp⁻¹)) →
      ∃ a : kl p, a ^ q = a ∧ a ^ n = (c • (Xp * Fp.rhob g * Xp⁻¹)).val.det) :
    BigMonodromyGoursatFq Fp Fl q := by
  have hl0 : l ≠ 0 := (Fact.out : l.Prime).ne_zero
  have h4 : ∀ h : GL (Fin n) (kl p), DworkFamily.M.HasFrobeniusFixedEntries q h → h.val.det = 1 →
      ∃ g, Geo g ∧ (∃ c : (kl p)ˣ, Xp * Fp.rhob g * Xp⁻¹ = c • h) ∧
        ∃ c' : (kl l)ˣ, Fl.rhob g = c' • 1 := fun h hr hd =>
    h4₀ h hr ⟨1, one_pow _, by rw [hd, one_pow]⟩
  have hfix : ∀ g, ScalesParameterByRootOfUnity N n u g → ∃ μ : (kl p)ˣ,
      DworkFamily.C.Fix q ((μ : kl p) • ((Xp⁻¹)⁻¹.val * (Fp.rhob g).val * (Xp⁻¹).val)) := by
    intro g hg
    obtain ⟨c, hc⟩ := h1 g hg
    refine ⟨c, ?_⟩
    rw [inv_inv]
    exact fun i j => hc i j
  refine ⟨⟨Xp⁻¹, hfix⟩, ⟨Xp⁻¹, hfix, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩
  · intro A hA hd
    obtain ⟨g, hg, ⟨c, hc⟩, -⟩ := h4 A (fun i j => hA i j) hd
    refine ⟨g, hg, ?_⟩
    have := innerAut_eq_of_eq_units_smul (Fp.rhob g) (Xp⁻¹ * A * (Xp⁻¹)⁻¹) c (by
      rw [inv_inv]; exact conj_smul Xp _ A c hc)
    exact this
  · intro g₁ g₂ hg₁ hg₂
    have hw : Geo (g₁ * g₂⁻¹) := C.InnerActionGeometricSubgroup.geo_mul hg₁ (C.InnerActionGeometricSubgroup.geo_inv hg₂)
    have i₂ := mem_groupZero_of_geometric hP g₂ hg₂
    have iw := mem_groupZero_of_geometric hP _ hw
    obtain ⟨c, hc⟩ := h1 _ iw
    obtain ⟨g', hg', ⟨c₂, hc₂⟩, c', hc'⟩ := h4₀ _ hc (hgeo _ hw c hc)
    have i' := mem_groupZero_of_geometric hP g' hg'
    refine ⟨g' * g₂, C.InnerActionGeometricSubgroup.geo_mul hg' hg₂, ?_, ?_⟩
    · have e1 : Fp.rhob g₁ = Fp.rhob (g₁ * g₂⁻¹) * Fp.rhob g₂ := by
        rw [← Fp.mul _ _ iw i₂, inv_mul_cancel_right]
      have e2 := conj_smul Xp _ _ c₂ hc₂
      have e3 : (Xp⁻¹ * (c • (Xp * Fp.rhob (g₁ * g₂⁻¹) * Xp⁻¹)) * Xp).val =
          (c : kl p) • (Fp.rhob (g₁ * g₂⁻¹)).val := by
        rw [Units.val_mul, Units.val_mul, val_smul, Units.val_mul, Units.val_mul, Matrix.mul_smul,
          Matrix.smul_mul]
        congr 1
        have hx : (Xp⁻¹).val * Xp.val = 1 := by rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
        calc (Xp⁻¹).val * (Xp.val * (Fp.rhob (g₁ * g₂⁻¹)).val * (Xp⁻¹).val) * Xp.val
            = ((Xp⁻¹).val * Xp.val) * (Fp.rhob (g₁ * g₂⁻¹)).val * ((Xp⁻¹).val * Xp.val) := by
              simp only [mul_assoc]
          _ = _ := by rw [hx, one_mul, mul_one]
      apply innerAut_eq_of_eq_units_smul _ _ (c₂ * c)
      rw [Fp.mul _ _ i' i₂, e1, Units.val_mul, Units.val_mul, e2, e3, smul_smul, Matrix.smul_mul,
        Units.val_mul]
    · apply innerAut_eq_of_eq_units_smul _ _ c'
      rw [Fl.mul _ _ (mem_groupZero_of_geometric hP g' hg') (mem_groupZero_of_geometric hP g₂ hg₂), hc', Units.val_mul,
        val_smul, Units.val_one, Matrix.smul_mul, one_mul]
  · intro Z hZ
    refine C.InnerActionGeometricSubgroup.scal_of q hq0 Xp Z fun h hr hd => ?_
    obtain ⟨g, hg, ⟨c, hc⟩, -⟩ := h4 h hr hd
    exact ⟨c, Fp.rhob g, hc, hZ g hg⟩
  · intro Z hZ
    refine C.InnerActionGeometricSubgroup.scal_of l hl0 Xl Z fun h hr hd => ?_
    obtain ⟨g, hg, hh⟩ := h3 h hr hd
    refine ⟨1, Fl.rhob g, ?_, hZ g hg⟩
    rw [hh, one_smul]
    group
  · intro V hV
    refine irr_of hP.np.one_lt q hq0 Xp V fun h hr hd => ?_
    obtain ⟨g, hg, ⟨c, hc⟩, -⟩ := h4 h hr hd
    exact ⟨c, Fp.rhob g, hc, hV g hg⟩
  · intro V hV
    refine irr_of hP.np.one_lt l hl0 Xl V fun h hr hd => ?_
    obtain ⟨g, hg, hh⟩ := h3 h hr hd
    refine ⟨1, Fl.rhob g, ?_, hV g hg⟩
    rw [hh, one_smul]
    group

end DworkFamily.DworkMonodromyAllRanks.GoursatStructureAnyRank
