import ArtinConjecture.AllFields.Assembly.Induction.Descent
import ArtinConjecture.AllFieldsProofs.PadicGroups.TriangularLevelData.DiagonalConjugation
import ArtinConjecture.AllFieldsProofs.HeckeAlgebras.SchwartzHomology.CongruenceSubgroups
noncomputable section
open CategoryTheory NumberField Filter Topology ArtinAllFieldsProofs.P3_11
open scoped Classical Pointwise
open AdelicSymplecticBasics (Pl Fv)
open ArithmeticGroupCohomology (GLa GLq rationalToAdelicGL₅ localToAdelicGL localComponentGL)
namespace ArtinAllFields.GaloisLifts.Classicality₂.ClassicalControl
open Top Top.InductionDescent₂
open ArtinAllFieldsLemmas.TriangularLevelData (IsCongruentOneModPrimePower exists_ldu_of_congruent_one glue conj_diag contract eq_offDiagScaling_of_components conj_up conj_low off_place p_ne norm_p)
open ArtinAllFieldsLemmas.SchwartzCongruenceSubgroups (lowerUnitriangular)
variable {K F : Type} [Field K] [NumberField K] [NormedField F] {N b p : ℕ} [Fact p.Prime] {v w : Pl K} {S : Finset (Pl K)} {P : Pl K → Prop} {g : GLa K N}

def it : GL (Fin N) F →* GL (Fin N) F := .mk' (fun x => ⟨x⁻¹.val.transpose, x.val.transpose,
  by rw [← Matrix.transpose_mul, Units.mul_inv, Matrix.transpose_one], by rw [← Matrix.transpose_mul, Units.inv_mul, Matrix.transpose_one]⟩)
  fun _ _ => Units.ext (Matrix.transpose_mul ..)

theorem it_diag_eq_inv (t : Fin N → Fˣ) : it (Loc.diag t) = (Loc.diag t)⁻¹ := Units.ext (Matrix.diagonal_transpose _)
theorem val_diag (t : Fin N → Fˣ) : (Loc.diag t).1 = .diagonal fun i => t i := rfl

def upU : Subgroup (GL (Fin N) F) := (lowerUnitriangular F N).comap it

theorem mem_upperUnipotent_iff₂ {x : GL (Fin N) F} : x ∈ upU ↔ x.1.BlockTriangular id ∧ ∀ j, x.1 j j = 1 :=
  ((lowerUnitriangular F N).inv_mem_iff (x := it x)).symm.trans (and_congr ⟨fun h i j => h j i, fun h _ _ k => h k⟩ .rfl)

theorem mem_diag {x : GL (Fin N) F} : x ∈ Loc.diag.range ↔ x.1.IsDiag := by
  refine ⟨by rintro ⟨t, rfl⟩; exact Matrix.isDiag_diagonal _, fun h => ?_⟩
  have := Pi.isUnit_iff.1 (Matrix.isUnit_diagonal.1 (h.diagonal_diag.symm ▸ x.isUnit))
  exact ⟨fun i => (this i).unit, Units.ext h.diagonal_diag⟩

def ch (w : Pl K) : ℕ := ringChar (𝓞 K ⧸ w.asIdeal)

instance instFactPrimeCh : Fact (ch w).Prime :=
  have := Ideal.finiteQuotientOfFreeOfNeBot _ w.ne_bot
  ⟨CharP.char_is_prime (𝓞 K ⧸ w.asIdeal) (ringChar (𝓞 K ⧸ w.asIdeal))⟩

theorem residueChar_mem_asIdeal₂ (w : Pl K) : (ch w : 𝓞 K) ∈ w.asIdeal := Ideal.Quotient.eq_zero_iff_mem.1 (ringChar.Nat.cast_ringChar (R := 𝓞 K ⧸ w.asIdeal))

theorem residueChar_eq_of_mem (h : (p : 𝓞 K) ∈ w.asIdeal) : ch w = p := CharP.ringChar_of_prime_eq_zero Fact.out (Ideal.Quotient.eq_zero_iff_mem.2 h)

variable (N b w) in
def principalCongruenceSubgroup₁₁ : Subgroup (GL (Fin N) (Fv K w)) := ArtinAllFieldsLemmas.SchwartzCongruenceSubgroups.cong N w (ch w ^ (b + 1))

theorem mem_principalCongruenceSubgroup_iff₃ {x} : x ∈ principalCongruenceSubgroup₁₁ N b w ↔ IsCongruentOneModPrimePower (ch w) (b + 1) w x.1 := ArtinAllFieldsLemmas.SchwartzCongruenceSubgroups.mem_cong _ _ b.succ_pos w (residueChar_mem_asIdeal₂ w) x

theorem ball_iff {x a : Fv K w} :
    (∃ y ∈ w.adicCompletionIntegers K, x = a + (ch w : Fv K w) ^ b * y) ↔ x ∈ Metric.closedBall a ‖(ch w : Fv K w) ^ b‖ := by
  have ne := pow_ne_zero b (p_ne (p := ch w) w)
  rw [mem_closedBall_iff_norm, ← div_le_one (norm_pos_iff.2 ne), ← norm_div, Valued.toNormedField.norm_le_one_iff]
  exact ⟨by rintro ⟨y, h, rfl⟩; rwa [add_sub_cancel_left, mul_div_cancel_left₀ _ ne], fun h => ⟨_, h, by rw [mul_div_cancel₀ _ ne, add_sub_cancel]⟩⟩

theorem open_ball (a : Fv K w) : IsOpen (Metric.closedBall a ‖(ch w : Fv K w) ^ b‖) :=
  IsUltrametricDist.isOpen_closedBall _ (norm_ne_zero_iff.2 (pow_ne_zero b (p_ne w)))

section
variable (N b S P)
def split (H H' : ∀ w : Pl K, Subgroup (GL (Fin N) (Fv K w))) : Subgroup (GLa K N) := ArithmeticGroupCohomology.prodGL fun w => if P w then H w else H' w
def lev (w : Pl K) : Subgroup (GL (Fin N) (Fv K w)) := if w ∈ S then principalCongruenceSubgroup₁₁ N b w else SymplecticTransfer.IntegralGLSubgroup w (Fin N)
def Lev : Subgroup (GLa K N) := ArithmeticGroupCohomology.prodGL (lev N b S)
def Up : Subgroup (GLa K N) := split N P (fun _ => upU) fun _ => ⊥
def Off : Subgroup (GLa K N) := split N P (fun _ => ⊥) (lev N b S)
end

theorem mem_split {H H'} : g ∈ split N P H H' ↔ ∀ w, (P w → localComponentGL w g ∈ H w) ∧ (¬ P w → localComponentGL w g ∈ H' w) :=
  Subgroup.mem_iInf.trans (forall_congr' fun w => by by_cases h : P w <;> simp [h])

theorem lev_on (h : w ∈ S) : lev N b S w = principalCongruenceSubgroup₁₁ N b w := if_pos h

theorem integralGL_eq_maxCompact : SymplecticTransfer.IntegralGLSubgroup w (Fin N) = Loc.maxCompact _ _ := congrArg Subgroup.closure (Set.ext fun _ => by simp only [SymplecticTransfer.IsIntegralMatrix₃, forall_and])

theorem isLev : ArithmeticGroupCohomology.IsLev (lev N b S) := by
  refine ⟨fun w => ?_, S.finite_toSet.subset fun w h => by_contra fun k => h (if_neg k)⟩
  unfold lev; split_ifs
  · refine ⟨?_, fun x h => (exists_ldu_of_congruent_one b.succ_pos (residueChar_mem_asIdeal₂ w) (mem_principalCongruenceSubgroup_iff₃.1 h)).1⟩
    change IsOpen {x | x ∈ principalCongruenceSubgroup₁₁ N b w}
    simp only [mem_principalCongruenceSubgroup_iff₃, IsCongruentOneModPrimePower, ball_iff, Set.setOf_forall]
    exact isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j => (open_ball _).preimage (Units.continuous_val.matrix_elem i j)
  · exact ⟨SymplecticTransfer.integralGLSubgroup_open, le_rfl⟩

theorem closed_Up : IsClosed (Up N P : Set (GLa K N)) := by
  rw [Up, split, ArithmeticGroupCohomology.prodGL, Subgroup.coe_iInf]
  refine isClosed_iInter fun w => IsClosed.preimage (continuous_cmp w) ?_
  split_ifs
  · change IsClosed {x : GL (Fin N) (Fv K w) | x ∈ upU}
    simp only [mem_upperUnipotent_iff₂, Matrix.BlockTriangular, Set.setOf_and, Set.setOf_forall]
    have c (i j a) : IsClosed {x : GL (Fin N) (Fv K w) | x.1 i j = a} := isClosed_eq (Units.continuous_val.matrix_elem i j) continuous_const
    exact (isClosed_iInter fun _ => isClosed_iInter fun _ => isClosed_iInter fun _ => c ..).inter (isClosed_iInter fun _ => c ..)
  · have : T2Space (GL (Fin N) (Fv K w)) := Units.instT2Space
    exact isCompact_singleton.isClosed

end ArtinAllFields.GaloisLifts.Classicality₂.ClassicalControl
