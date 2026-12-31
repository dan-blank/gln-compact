import AnabelianGeometry.ProPGrothendieckConjecture.MetabelianQuotients
import AnabelianGeometry.ProPGrothendieckConjecture.CurveGroupHomomorphisms.InertiaGeneratedSubgroup
import AnabelianGeometry.ProPGrothendieckConjecture.ProSigmaHomConjecture.Assembly
import AnabelianGeometry.AbsoluteGrothendieckConjecture.LocalTheoremCompleteCurves

noncomputable section
namespace ProPGrothendieck.MetabelianQuotients
open AbsoluteGrothendieck AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ClassGroupPTorsion
open AbsoluteGrothendieck.L0 (Qb chi form GaussField₂)
open AbsoluteGrothendieck.ClosedSurfaceGroupGalois.L0 (Base Arith Ctx Mod Pt)
open AbsoluteGrothendieck.TowerFormsPoints.KY (gaussFieldAlgebraOverPadicAlgCl algebraicIndependent_theta_over_constants algebraicIndependent_theta_over_algClosure norm_theta_eq_one₂)
open AbsoluteGrothendieck.TowerFormsPoints.PT (fixedConstantsThetaField pt_H0_le pt_alg_trans pt_fix_closure pt_mem_of_alg isAlgebraicOverSubfield_fixedConstantsThetaField pt_rat pt_res_eq pt_θ_H0)
variable {p : ℕ} [Fact p.Prime]

theorem mat_self {CC : Type} [Field CC] (K : Subfield CC) {s : CC} (h : s ∈ K) : isAlgebraicOverSubfield K s :=
  ⟨(Polynomial.X - Polynomial.C (⟨s, h⟩ : K)).map K.subtype, ((Polynomial.monic_X_sub_C _).map _).ne_zero,
    fun n => by rw [Polynomial.coeff_map]; exact Subtype.prop _, by simp⟩

section
variable {Ω : Type} [Field Ω] [Algebra (RatFunc (Qb p)) Ω] [Algebra (Qb p) Ω] [IsScalarTower (Qb p) (RatFunc (Qb p)) Ω]
  [Algebra.IsAlgebraic (RatFunc (Qb p)) Ω] {CC : Type} [NontriviallyNormedField CC]
theorem mat_alg (io : Ω →+* CC) (K : Subfield CC) (hx : isAlgebraicOverSubfield K (io (algebraMap (RatFunc (Qb p)) Ω RatFunc.X)))
    (hq : ∀ c : Qb p, isAlgebraicOverSubfield K (io (algebraMap (Qb p) Ω c))) (b : Ω) : isAlgebraicOverSubfield K (io b) := by
  let S : Set CC := insert (io (algebraMap (RatFunc (Qb p)) Ω RatFunc.X)) (Set.range fun c : Qb p => io (algebraMap (Qb p) Ω c))
  let L1 : Subfield CC := Subfield.closure ((K : Set CC) ∪ S)
  let E : IntermediateField (Qb p) Ω := (L1.comap io).toIntermediateField fun s =>
    Subfield.subset_closure (Set.mem_union_right _ (Set.mem_insert_of_mem _ ⟨s, rfl⟩))
  have hle : IntermediateField.adjoin (Qb p) {algebraMap (RatFunc (Qb p)) Ω RatFunc.X} ≤ E :=
    IntermediateField.adjoin_simple_le_iff.mpr (Subfield.subset_closure (Set.mem_union_right _ (Set.mem_insert _ _)))
  refine pt_alg_trans K S ?_ ?_
  · rintro t (rfl | ⟨c, rfl⟩)
    exacts [hx, hq c]
  · obtain ⟨Q, hQm, hQ⟩ := Algebra.IsIntegral.isIntegral (R := RatFunc (Qb p)) b
    refine ⟨Q.map (io.comp (algebraMap (RatFunc (Qb p)) Ω)), (hQm.map _).ne_zero, fun k => ?_, ?_⟩
    · rw [Polynomial.coeff_map]
      exact hle (pt_rat _)
    · rw [Polynomial.eval_map, ← Polynomial.hom_eval₂, hQ, map_zero]

theorem mat_keep [IsAlgClosed Ω] (io : Ω →+* CC) (σ : RingAut CC) (hx : σ (io (algebraMap (RatFunc (Qb p)) Ω RatFunc.X)) ∈ Set.range io)
    (hq : ∀ c : Qb p, σ (io (algebraMap (Qb p) Ω c)) ∈ Set.range io) (b : Ω) : σ (io b) ∈ Set.range io :=
  pt_mem_of_alg io.fieldRange (IsAlgClosed.of_ringEquiv Ω _ io.rangeRestrictFieldEquiv)
    (mat_alg (p := p) ((σ : CC →+* CC).comp io) _ (mat_self _ hx) (fun c => mat_self _ (hq c)) b)
end

def classNumbersRelation {n : ℕ} (G : GaussField₂ p n) (E : Fin n → Fin n → G.CC) (t : (Fin n → Fin n → G.CC) × (Fin n → Fin n → Fin n → G.CC)) : Prop :=
  ∃ (L : Subfield G.CC) (x0 : G.CC) (F : Polynomial G.CC) (hL : GaussFieldAbelConverse.GenOver G.FF L x0 F) (D : Fin n → G.CC → G.CC) (d y : Fin n → G.CC)
    (r : Fin n → Fin n → G.CC), isLogDerivations (G.ext hL) D ∧
    (∀ L' x1 F' (hL' : GaussFieldAbelConverse.GenOver G.FF L' x1 F') D', isLogDerivations (G.ext hL') D' → ∀ k, ∀ s ∈ L, s ∈ L' → D' k s = D k s) ∧
    (∃ k, d k ≠ 0) ∧ y ≠ 0 ∧ (∀ j k, E j k * G.θ k = - (y j * d k)) ∧ (∀ a b, y a / y b ∈ L ∧ ∀ k, D k (y a / y b) = r a b * d k) ∧
    t = (fun a b => y a / y b, fun j a b => r a b / y j)

theorem classNumbersRelation_unique {n : ℕ} {G : GaussField₂ p n} {E t t'} (h : classNumbersRelation G E t) (h' : classNumbersRelation G E t') : t = t' := by
  obtain ⟨L, x0, F, hL, D, d, y, r, -, a2, ⟨k, a3⟩, a4, a5, a6, rfl⟩ := h
  obtain ⟨L', x1, F', hL', D', d', y', r', b1, -, -, -, b5, b6, rfl⟩ := h'
  have e : ∀ j, y j * d k = y' j * d' k := fun j => neg_injective ((a5 j k).symm.trans (b5 j k))
  obtain ⟨j0, h0⟩ := Function.ne_iff.1 a4
  have b3 : d' k ≠ 0 := right_ne_zero_of_mul (e j0 ▸ mul_ne_zero h0 a3)
  have e1 : ∀ a b, y a / y b = y' a / y' b := fun a b => by
    rw [← mul_div_mul_right _ _ a3, e, e, mul_div_mul_right _ _ b3]
  refine Prod.ext (funext₂ e1) (funext₃ fun j a b => ?_)
  show r a b / y j = r' a b / y' j
  rw [← mul_div_mul_right _ _ a3, e, ← (a6 a b).2 k, ← a2 _ _ _ hL' D' b1 k _ (a6 a b).1 (e1 a b ▸ (b6 a b).1), e1, (b6 a b).2 k,
    mul_div_mul_right _ _ b3]

end ProPGrothendieck.MetabelianQuotients
