import GaussianModel.FormsAsCovers.ShtukaSquare.NearlyRegularModules.BeilinsonTruncation
import GaussianModel.FormsAsCovers.ShearedStability.Deformation
import GaussianModel.AllRanks.Complexes.StabilityConditions

noncomputable section
namespace FormsAsCovers.Blur.Letters
open CategoryTheory Limits Real Set RamanujanBound RamanujanBound.Slicing RamanujanBound.Axes RamanujanBound.Axes.Large RamanujanBound.Lines RamanujanBound.Descent

variable {G B S : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜]
  {r : ℕ} [NeZero r] {𝔸 : Axes 𝒜 r} {R : Type} [Ring R] [BigLength R] {s : Scale r} {σ τ : Stability (𝔸.Mod R)} {X Y Z : 𝔸.Large R} {η : ℝ}

theorem rk_low_le (turns : σ.Turns τ.toSlicing id (1 / 10)) (a : Low s σ X) (b : Low s σ Y) (c : Low s σ Z) (t : IsExt X Y Z) :
    τ.rk 0 b.A ≤ τ.rk 0 a.A + τ.rk 0 c.A := by
  have := pi_le_four
  obtain ⟨f, g, t⟩ := t
  obtain ⟨j, -, ext⟩ := nine (FinPart.isTri_iff.1 (tri_cone (a.map b f))) t (a.map_i b f)
  obtain ⟨v, e⟩ := upper_lift c.upper ((ext_cone (a.map b f)).below₃ a.below b.below) j
  have up := turns.above (above_cone (θ := 3 - π) e c.upper.mono (ext.upper₃ a.upper b.upper.mono))
  linarith [τ.rk_le₂ (ext_cone (a.map b f)) 0, τ.rk_le₁ (ext_cone v) 0, τ.rk_of_above (θ := 0 - π) (E := cone v) up]

variable (st : Standard s σ)
include st

theorem isComplete [Algebra ℚ R] : Shear.IsComplete σ :=
  have : Algebra (ZMod 0) R := Ring.toIntAlgebra R
  have := (Grand.GradedComplexes.exists_free R 𝔸).choose_spec.1.some.isRightAdjoint
  have : PreservesLimitsOfShape (Discrete ℕ) (𝔸.U R) := comp_preservesLimitsOfShape ..
  (KeepsSize.milnor (C := s.C) ⟨by linarith [s.one_le_C], esize_U_le s, esize_le_U s⟩ (stab_milnor _) st.turns_U).complete.of_le σ.isNorm
    st.norm_le st.mass_le

theorem exists_compare (a : Low s σ X) {L : (lines r).Mod R} {V} {i : L.obj ⟶ (𝔸.U R).obj X} {q : _ ⟶ V} (t : IsTri i q) (ge : BoxCohomologyVanishesBelow s.far 1 V) :
    ∃ k : (FinPart.map (𝔸.U R)).obj a.A ⟶ L, k.hom ≫ i = (𝔸.U R).map a.i ∧ (s.lines R).mass (cone k) ≤ κ * high (s.lines R) L ∧
      σ.mass (σ.hi (2 / 5) a.A) ≤ 2 * (κ * high (s.lines R) L) := by
  have := s.pos; have := s.le; have := pi_gt_d2
  have v := (s.upper_of_box (θ := 31 / 10) ge).of_iso t.coneIso.symm
  obtain ⟨k, e⟩ := upper_lift v (st.turns_U.below a.below).mono ((𝔸.U R).map a.i)
  have up : (s.lines R).above (3 / 10) (cone k) := above_cone e v.mono (a.lines.of_iso (coneMap ..).symm).mono
  have l := mass_le_high _ (ext_cone k) (st.turns_U.below a.below).mono up
  obtain ⟨W, x, y⟩ := ((σ.isExt (2 / 5) a.A).map (FinPart.map (𝔸.U R))).assoc (ext_cone k)
  have := mass_le_high _ x (st.turns_U.below (σ.below_lo ..)).mono (y.above₂ (st.turns_U.above (σ.above_hi ..)).mono up)
  exact ⟨k, e, l, by linarith [st.mass_le_U (σ.hi (2 / 5) a.A), (s.lines R).isNorm.le₁ y]⟩

end FormsAsCovers.Blur.Letters
