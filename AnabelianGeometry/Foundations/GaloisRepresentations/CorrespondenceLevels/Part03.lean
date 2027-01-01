import Mathlib
import AnabelianGeometry.Foundations.GaloisRepresentations.EquivariantCorrespondence.Levels
import AnabelianGeometry.Foundations.GaloisRepresentations.CorrespondenceLevels.IntegerMultiples
noncomputable section
open Classical
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
section D
variable {l : ℕ} [Fact l.Prime] {k : FinitePadicSubfield l} {ρ : ℝ} {f : ℕ} {R : Type} [NormedCommRing R] {P : HeightTwoPeriodRing k ρ f R} {r : ℕ}
  {Ω κ F : Type} [Field Ω] [Field κ] [Field F] [Algebra Ω F] {b : ConstantFieldWithResidueMap l Ω κ}
  {M : GaussModel b F} {τ : Au l → ConstantPreservingAut₃ Ω F} {S : Sv P r} {a : κ} {ε : ℤˣ}

theorem exists_sum_Uc_of_mem_La (hG3 : G3) (hY0 : Y0) (hU0 : U0) (hE2 : E2) (X : ModelInDiscsAtInfinity M τ S.C) (E : El P b a ε)
    {J : CoverHom E S} (hJ : J ∈ InducedHomLattice X E) :
    ∃ (v : ∀ i, PtL a (M.Fb i)) (Jv : Fin M.n → CoverHom E S), (∀ i, IsInducedByPoint X E i (v i) (Jv i)) ∧ J = ∑ i, Jv i := by
  induction hJ using AddSubgroup.closure_induction with
  | mem x hx =>
    obtain ⟨i0, u, hu⟩ := hx
    refine ⟨Function.update (fun i => (0 : PtL a (M.Fb i))) i0 u, Pi.single i0 x, fun i => ?_, ?_⟩
    · rcases eq_or_ne i i0 with rfl | h
      · simpa using hu
      · rw [Function.update_of_ne h, Pi.single_eq_of_ne h]
        exact Uc_zero_zero hG3 hY0 hU0 hE2 X E i
    · rw [Finset.sum_pi_single']; simp
  | zero =>
    exact ⟨0, 0, fun i => Uc_zero_zero hG3 hY0 hU0 hE2 X E i, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨v1, J1, h1, rfl⟩ := hx
    obtain ⟨v2, J2, h2, rfl⟩ := hy
    exact ⟨v1 + v2, J1 + J2, fun i => Uc_add₂ hG3 hY0 hU0 hE2 X E i (h1 i) (h2 i),
      by rw [← Finset.sum_add_distrib]; rfl⟩
  | neg x _ hx =>
    obtain ⟨v1, J1, h1, rfl⟩ := hx
    exact ⟨-v1, -J1, fun i => Uc_neg hG3 hY0 hU0 hE2 X E i (h1 i), by rw [← Finset.sum_neg_distrib]; rfl⟩

theorem exists_La_comp_of_mem_Lv (X : ModelInDiscsAtInfinity M τ S.C) (E : El P b a ε) {V : Type} [AddCommGroup V] [Module ℚ_[l] V]
    (ι : V →ₗ[ℚ_[l]] S.Z) {j : V →ₗ[ℚ_[l]] E.toSv.Z} (hj : j ∈ MapSubgroupAlongEmbedding X E ι) : ∃ j' ∈ InducedHomLattice X E, j = j' ∘ₗ ι := by
  induction hj using AddSubgroup.closure_induction with
  | mem x hx => exact hx
  | zero => exact ⟨0, zero_mem _, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨j1, m1, rfl⟩ := hx
    obtain ⟨j2, m2, rfl⟩ := hy
    exact ⟨j1 + j2, add_mem m1 m2, by rw [LinearMap.add_comp]⟩
  | neg x _ hx =>
    obtain ⟨j1, m1, rfl⟩ := hx
    exact ⟨-j1, neg_mem m1, by rw [LinearMap.neg_comp]⟩

theorem exists_linearIndependent_mem_of_rank_span {K H : Type} [Field K] [AddCommGroup H] [Module K H] (A : Set H) (m : ℕ)
    (h : Module.finrank K (Submodule.span K A) = m) : ∃ x : Fin m → H, (∀ q, x q ∈ A) ∧ LinearIndependent K x := by
  obtain ⟨bs, hbs, hbspan, hbli⟩ := exists_linearIndependent K A
  have hfr : Module.finrank K (Submodule.span K bs) = m := by rw [hbspan]; exact h
  rcases Nat.eq_zero_or_pos m with h0 | hpos
  · subst h0
    exact ⟨Fin.elim0, fun q => q.elim0, linearIndependent_empty_type⟩
  · have : Module.Finite K (Submodule.span K bs) := Module.finite_of_finrank_pos (by omega)
    have hr : Cardinal.mk bs = Cardinal.mk (Fin m) := by
      rw [← rank_span_set hbli, ← Module.finrank_eq_rank, hfr, Cardinal.mk_fin]
    obtain ⟨eqv⟩ := Cardinal.eq.mp hr
    exact ⟨fun q => (eqv.symm q : H), fun q => hbs (eqv.symm q).2, hbli.comp _ eqv.symm.injective⟩

theorem LtL_existsEquivariantCorrespondence_rel_pick (hG3 : G3) (hY0 : Y0) (hU0 : U0) (hE2 : E2) {F' : Type} [Field F'] [Algebra Ω F']
    {M' : GaussModel b F'} {τ' : Au l → ConstantPreservingAut₃ Ω F'} {r' : ℕ} {S' : Sv P r'} (X : ModelInDiscsAtInfinity M τ S.C) (X' : ModelInDiscsAtInfinity M' τ' S'.C)
    (E : El P b a ε) {V W : Type} [AddCommGroup V] [Module ℚ_[l] V] [AddCommGroup W] [Module ℚ_[l] W]
    (ι : V →ₗ[ℚ_[l]] S.Z) (ι' : W →ₗ[ℚ_[l]] S'.Z) (ps : V →ₗ[ℚ_[l]] W) (i' : Fin M'.n) (u' : PtL a (M'.Fb i'))
    (hSa : ∀ jj ∈ InducedHomLattice X' E, IsInSaturation (MapSubgroupAlongEmbedding X E ι) (jj ∘ₗ ι' ∘ₗ ps)) :
    ∃ (vs : ∀ i, PtL a (M.Fb i)) (Ns : ℤ), Ns ≠ 0 ∧ ∀ (J : CoverHom E S') (Jv : Fin M.n → CoverHom E S), IsInducedByPoint X' E i' u' J →
      (∀ i, IsInducedByPoint X E i (vs i) (Jv i)) → Ns • (J ∘ₗ ι' ∘ₗ ps) = (∑ i, Jv i) ∘ₗ ι := by
  obtain ⟨J0, hJ0, hJu⟩ := existsUnique_Uc hG3 hY0 hU0 X' E i' u'
  obtain ⟨Nz, hNz, hm⟩ := hSa J0 (AddSubgroup.subset_closure ⟨i', u', hJ0⟩)
  obtain ⟨j', hj', hjeq⟩ := exists_La_comp_of_mem_Lv X E ι hm
  obtain ⟨vs, Jv0, hv, rfl⟩ := exists_sum_Uc_of_mem_La hG3 hY0 hU0 hE2 X E hj'
  refine ⟨vs, Nz, hNz, fun J Jv hJ hJv => ?_⟩
  have hJv0 : Jv = Jv0 := funext fun i => Uc_unique hG3 hY0 hU0 X E i (hJv i) (hv i)
  rw [hJv0, hJu J hJ]
  exact hjeq

end D
end PadicSections.G.LocalCurveModels

namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory

theorem choose_fst_eq_of_Co {K : Type} [Field K] {a : K} {p : Pt a} {c y : K} (h : HasAffineCoordinates₂ p c y) :
    (if h : ∃ q : K × K, HasAffineCoordinates₂ p q.1 q.2 then h.choose.1 else 0) = c := by
  have hex : ∃ q : K × K, HasAffineCoordinates₂ p q.1 q.2 := ⟨(c, y), h⟩
  rw [dif_pos hex]
  obtain ⟨h1, e1⟩ := hex.choose_spec
  obtain ⟨h2, e2⟩ := h
  have e := e2.symm.trans e1
  simp only [WeierstrassCurve.Affine.Point.some.injEq] at e
  exact e.1.symm

end PadicSections.G.LocalCurveModels
