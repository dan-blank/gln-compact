import AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.CyclotomicCharacter.Steps
import ForMathlib.Compatibility.MemLp
import AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.CyclotomicCharacter.Lemmas

noncomputable section
namespace ProPGrothendieck.AbsoluteGenusZero.N
open Module Function PadicSections.B PadicSections.G.SectionDatumSenTheory PadicSections.G.LocalCurveModels
open PadicSections.G.ArtinSchreierPicard (Ac OnK PicardTorsionBasis Cor IsPrincipalDivisorOf IsArtinSchreierCurve)
open scoped Classical
section
variable {κ L L' : Type} [Field κ] [Field L] [Field L'] [Algebra κ L] [Algebra κ L'] (a : κ)
theorem pointMap_add (e : L →ₐ[κ] L') (u v : PtL a L) : H.mp a e (u + v) = H.mp a e u + H.mp a e v :=
  LtL_existsEquivariantCorrespondence_im_add e.toRingHom (e.commutes a) u v
theorem pointMap_nonconstant (e : L →ₐ[κ] L') {u : PtL a L} (h : IsNonconstantPoint a u) : IsNonconstantPoint a (H.mp a e u) := by
  rintro ⟨P, hP⟩
  refine h ⟨P, ?_⟩
  have h1 : H.mp a e (u - ct a P) = 0 := by
    have := pointMap_add a e (u - ct a P) (ct a P)
    rw [sub_add_cancel, PadicSections.G.LtL_T1_B.map_constantPoint, hP] at this
    exact (add_eq_right.1 this.symm)
  have h2 : ∀ v : PtL a L, H.mp a e v = 0 → v = 0 := by
    rintro (_ | ⟨x, y, h⟩) hv
    · rfl
    · obtain ⟨h', e'⟩ := LtL_E2_E.mp_some a e h
      rw [e'] at hv
      cases hv
  exact (sub_eq_zero.1 (h2 _ h1)).symm
theorem algHom_ext_of_adjoin_pair_eq_top {x w : L} (h : IntermediateField.adjoin κ {x, w} = ⊤) (e e' : L →ₐ[κ] L') (hx : e x = e' x) (hw : e w = e' w) : e = e' := by
  ext y
  have hy : y ∈ IntermediateField.adjoin κ {x, w} := h ▸ IntermediateField.mem_top
  induction hy using IntermediateField.adjoin_induction with
  | mem z hz => rcases hz with rfl | rfl <;> assumption
  | algebraMap c => rw [e.commutes, e'.commutes]
  | add p q _ _ hp hq => rw [map_add, map_add, hp, hq]
  | inv p _ hp => rw [map_inv₀, map_inv₀, hp]
  | mul p q _ _ hp hq => rw [map_mul, map_mul, hp, hq]
end
section
variable {l : ℕ} [Fact l.Prime] {k : FinitePadicSubfield l} {ρ : ℝ} {f r : ℕ} {R Ω κ F L : Type} [NormedCommRing R] [Field Ω] [Field κ] [Field F] [Field L] [Algebra Ω F] [Algebra κ L]
  {P : PadicSections.G.LocalCurveModels.HeightTwoPeriodRing k ρ f R} {b : ConstantFieldWithResidueMap l Ω κ} (M : GaussModel b F) {τ : Au l → ConstantPreservingAut₃ Ω F} {S : Sv P r} (a : κ) {ε : ℤˣ} (x w : F) (x₀ w₀ : L)
def mapsCoordinatesToReductions (i : Fin M.n) (e : L →ₐ[κ] M.Fb i) : Prop := e x₀ = M.red i x ∧ e w₀ = M.red i w
def modelPointOnPart (u : PtL a L) (i : Fin M.n) : PtL a (M.Fb i) := if h : ∃ e, mapsCoordinatesToReductions M x w x₀ w₀ i e then H.mp a h.choose u else 0
variable {M a} (X : ModelInDiscsAtInfinity M τ S.C) (E : El P b a ε)
def modelPointPartHom (u : PtL a L) (i : Fin M.n) : CoverHom E S := CoverHomOfPoint Pf.hG3 Pf.hY0 Pf.hU0 X E ⟨i, modelPointOnPart M a x w x₀ w₀ u i⟩
theorem modelPointPartHom_spec (u : PtL a L) (i : Fin M.n) : IsInducedByPoint X E i (modelPointOnPart M a x w x₀ w₀ u i) (modelPointPartHom x w x₀ w₀ X E u i) :=
  isInducedByPoint_coverHomOfPoint Pf.hG3 Pf.hY0 Pf.hU0 X E ⟨i, modelPointOnPart M a x w x₀ w₀ u i⟩
end
end ProPGrothendieck.AbsoluteGenusZero.N
