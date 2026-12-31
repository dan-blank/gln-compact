import ArtinConjecture.SolubleLayers.TwistPolynomials.GroundField.Twists
import ArtinConjecture.SolubleLayers.TwistPolynomials.GroundField.BilinearDensity
import ArtinConjecture.SolubleLayers.TwistPolynomials.Basic
import ArtinConjecture.SolubleLayers.TwistPolynomials.Dominance.Unfolding
noncomputable section
namespace ArtinSoluble.G.Base
open R Charts

variable {p : ℕ} [Fact p.Prime] {D : Setting p} {C : Ctx D} {v : Place p} {χ χ' η : C.UnitValuedFunctions} {b : Bool} {S : Set (Place p)}
  {ι σ B : Type} [CommRing B] {w : ι → Place p} {c : ι → ι}

variable (C) in
def ob (b : Bool) : C.UnitValuedFunctions := cond b C.om 1

theorem isFin_boolCharacter (b : Bool) : C.IsFin D.K (ob C b) := by cases b; exacts [Ctx.isFin_one le_rfl, Ctx.isFin_omega]

theorem isPoint_mul_boolCharacter {f} (h : C.IsPoint D.K false S χ f) (b : Bool) : C.IsPoint D.K b S (χ * ob C b) f :=
  ⟨h.level, h.R_subset, fun _ => rfl, h.small, fun g hg => (h.eq g hg).trans (congrArg _ (by cases b <;> simp [ob, mul_assoc, Char.omega_mul_self]))⟩

theorem mem_primesOf_range : v ∈ primesOf D.K.toSubgroup (Set.range w) ↔ ∃ i, v ∈ (w i).prime D.K := by simp [primesOf, Place.prime]

theorem map_pminor' [DecidableEq ι] {A : Type} [CommRing A] (f : A →+* B) (G : Matrix ι ι A) (J) : f (pminor G J) = pminor (G.map f) J := f.map_det _

theorem map_aeval' {A : Type} [CommRing A] {_ : Algebra ℤ A} (f : A →+* B) (x : ι → A) (g : MvPolynomial ι ℤ) :
    f (MvPolynomial.aeval x g) = MvPolynomial.aeval (fun i => f (x i)) g := by
  induction g using MvPolynomial.induction_on <;> simp [*]

namespace Pt
variable (P : Pt C)

theorem moves_mul_boolCharacter_iff (b : Bool) : C.Moves D.K (P.χ * ob C b) v ↔ C.Moves D.K P.χ v := Ctx.IsChar'.moves_iff (.inl P.twist.isChar) le_rfl (isFin_boolCharacter b)

variable {P}

open Polynomial in
theorem through_sys (d : Distinct D.K w) (t : ∀ i, P.PassesThroughLine b (w i)) (e) : (C.X.sys e b).Through P.S (marks C w) (C.red.comp P.f.toRingHom) := by
  have key : ∀ v, P.PassesThroughLine b v → C.red.comp P.f.toRingHom ((C.X.sys e b).euler P.S v (C.φ v)) = 0 ∧
      C.red.comp P.f.toRingHom ((C.X.sys e b).cofactor P.S (Base.mk C v)) ≠ 0 := fun v t => by
    obtain ⟨α, hα, h0, hs⟩ := C.root_spec t.line
    replace h0 : C.red (α 0) = rt C v := congrArg _ h0
    have hφ := isFrob_fr C t.line
    have hH : (C.X.sys e b).H v = C.X.H v := by
      rw [C.X.sys_H e b t.line.deep.1.not_mem_pPlaces hφ, D.eulerPoly_deep (Nine.eps_frob t.line.deep hφ), t.branch]; simp
    have hv : ∀ Q : C.X.Λ[X], C.red.comp P.f.toRingHom (aeval (Iwasawa.of _ (cl D.K.toSubgroup P.S (C.φ v))) Q) =
        (Q.map (algebraMap _ C.O)).eval₂ C.red (rt C v : C.κ)⁻¹ := fun Q => by
      change C.red (P.f _) = _
      rw [← aeval_algHom_apply, P.point.eq _ (φ_mem C t.line), aeval_def, hom_eval₂, eval₂_map, ← Units.val_inv_eq_inv_val, ← t.eq, coe_η,
        coe_fr C t.line]; rfl
    rw [System.euler, System.cofactor, hv, hv, hH, Polynomial.map_mul, ← derivative_map, hα, ← Finset.mul_prod_erase _ _ (Finset.mem_univ 0)]
    refine ⟨by simp [h0], ?_⟩
    simp [h0, eval₂_finset_prod, Finset.prod_eq_zero_iff]
    intro i hi x
    rw [sub_eq_zero, eq_comm, mul_inv_eq_one₀ (by simp)] at x
    exact hi (hs i (by rw [x, h0]))
  exact ⟨(kuriharaRichHypotheses_of_isPoint (isPoint_mul_boolCharacter P.point b) ((Ctx.IsChar'.nondeg_iff (.inl P.twist.isChar) le_rfl (isFin_boolCharacter b)).mpr P.nondeg) e).of_isUnit fun _ h => h.map C.red,
    fun i => C.isDeep (t i).line, fun i => (t i).notMem, fun i j g hg e => d i j ⟨g, hg, e⟩, fun i => (key _ (t i)).1, fun i => (key _ (t i)).2.isUnit⟩

variable [Fintype ι] [DecidableEq ι] [Fintype σ] [DecidableEq σ]

variable (P) in
structure Adj (χ' : C.UnitValuedFunctions) : Prop where
  twist : C.IsTwist D.K χ'
  anti : C.Anti D.K χ'
  good : C.IsGood D.K χ'
  red : ∀ g, C.red (χ' g) = C.red (P.χ g)
  reg : ∀ b, C.Reg D.K (χ' * ob C b)
  moves : ∀ v, ¬ C.Unr D.K χ' v → C.Moves D.K P.χ v

namespace Adj
variable (a : P.Adj χ')
include a

theorem level : IsLevel D.K (P.S ∪ cond' C χ') := P.level.union (isModulus_cond a.twist.isChar).toIsPrimeSet

end Adj

end Pt
end ArtinSoluble.G.Base
