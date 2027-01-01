import ArtinConjecture.GaloisFields.Statements.AutomorphyLifting.SphericalCuspForm
import Functoriality.SmallRank.AutomorphicForms.CuspFormVectors.LocalHeckeOperators
import Reciprocity.RegularWeight.PadicGroups.LocalLanglands.SatakeNormalisation
set_option autoImplicit false
open scoped Classical
open NumberField
noncomputable section
namespace ArtinGaloisProofs.SatakeLocalReciprocity
open LocalCorrespondence (lf)

section glob
variable {F : Type} [Field F] [NumberField F] {n : ℕ}

theorem sat_unique {v : RamanujanSelberg.Pl F} {φ : RamanujanSelberg.G F n → ℂ} (h0 : φ ≠ 0) {a b : Multiset ℂ}
    (ha : RamanujanSelberg.Sat v φ a) (hb : RamanujanSelberg.Sat v φ b) : a = b := by
  obtain ⟨ϖ, hϖ⟩ := (RamanujanSelberg.hkL F n v).2.2.1
  obtain ⟨g, hg⟩ : ∃ g, φ g ≠ 0 := not_forall.1 fun h => h0 (funext h)
  have hq : (0 : ℝ) < RamanujanSelberg.q v := by
    unfold RamanujanSelberg.q
    exact_mod_cast Nat.pos_of_ne_zero (by simpa [Ideal.absNorm_eq_zero_iff] using v.ne_bot)
  have hs : ∀ i ≤ n, a.esymm i = b.esymm i := fun i hi => by
    have h3 := (ha.2.2 ϖ hϖ i hi g).symm.trans (hb.2.2 ϖ hϖ i hi g)
    have h4 : ((√(RamanujanSelberg.q v) : ℝ) : ℂ) ^ (i * (n - i)) ≠ 0 :=
      pow_ne_zero _ (by exact_mod_cast (Real.sqrt_pos.2 hq).ne')
    exact mul_left_cancel₀ h4 (mul_right_cancel₀ hg h3)
  have hp : (a.map fun z => Polynomial.X - Polynomial.C z).prod =
      (b.map fun z => Polynomial.X - Polynomial.C z).prod := by
    rw [Multiset.prod_X_sub_X_eq_sum_esymm, Multiset.prod_X_sub_X_eq_sum_esymm, ha.1, hb.1]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [hs j (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj))]
  have := congrArg Polynomial.roots hp
  simpa [Polynomial.roots_multiset_prod_X_sub_C] using this

theorem sph_of {φ χ : RamanujanSelberg.G F n → ℂ} (hφ : ArtinGalois.Aut.Sph φ)
    (hχ : ∀ᶠ u in Filter.cofinite, ∀ b, RamanujanSelberg.Sat u φ b → RamanujanSelberg.Sat u χ b) : ArtinGalois.Aut.Sph χ := by
  filter_upwards [hφ, hχ] with u ⟨a, ha⟩ h
  exact ⟨a, h a ha⟩

theorem loc_of {v : RamanujanSelberg.Pl F} {φ χ : RamanujanSelberg.G F n → ℂ} (hφ : ArtinGalois.Aut.Sph φ) (hc : RamanujanSelberg.IsCuspForm χ)
    (hχ : ∀ᶠ u in Filter.cofinite, ∀ b, RamanujanSelberg.Sat u φ b → RamanujanSelberg.Sat u χ b) {σ : LocalCorrespondence.Irr (lf v) n}
    (h : ArtinGalois.Aut.Loc v φ σ) : ArtinGalois.Aut.Loc v χ σ := by
  obtain ⟨-, T, hT0, hTe, hTc⟩ := h
  refine ⟨sph_of hφ hχ, T, hT0, hTe, fun y hy => ⟨(hTc y hy).1, ?_⟩⟩
  filter_upwards [hφ, hχ, (hTc y hy).2] with u ⟨a, ha⟩ h1 h2
  intro b hb
  have e := sat_unique hc.ne hb (h1 a ha)
  subst e
  exact h2 _ ha

end glob

end ArtinGaloisProofs.SatakeLocalReciprocity
