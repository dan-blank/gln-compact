import Functoriality.SmallRank.PadicHodgeTheory.HodgeTate.SenCocharacter
import Functoriality.SmallRank.GaloisRepresentations.WeilDeligne.Statement
import Functoriality.SmallRank.GaloisRepresentations.WeilDeligne.InductionMackey
import Functoriality.SmallRank.GaloisRepresentations.TensorProductLifting.CyclicCharacter
import Functoriality.SmallRank.GaloisRepresentations.AutomorphyLifting.Descent
import Functoriality.SmallRank.GaloisRepresentations.AutomorphyLifting.CMCompositum
import Functoriality.SmallRank.Assembly.GaloisComparison.NonScalarImage
section
open scoped TensorProduct Matrix Classical
open Finset PadicHodge CharactersWithLocalConditions AutomorphyLiftingStatement
set_option linter.unusedSectionVars false
noncomputable section
namespace WeilDeligneTheory.S
variable {p : ℕ} [Fact p.Prime]
theorem emb_rel' (j j' : Qb →+* Ql p) : ∃ g : G, ∀ x, j (g x) = j' x := by
  let _ : Algebra Qb (Ql p) := j.toAlgebra
  have : IsScalarTower ℚ Qb (Ql p) := IsScalarTower.of_algebraMap_eq fun x => by simp
  exact ⟨AlgHom.restrictNormal' j'.toRatAlgHom Qb, AlgHom.restrictNormal_commutes j'.toRatAlgHom Qb⟩
theorem res_conj {j j' : Qb →+* Ql p} {g : G} (h : ∀ x, j (g x) = j' x) (γ) : PadicHodge.res j' γ = g⁻¹ * PadicHodge.res j γ * g := by
  ext x
  apply j'.injective
  rw [res_spec, ← h, ← res_spec, ← h]; simp
variable (hT : T.Tate p)
include hT
end WeilDeligneTheory.S
end
end
section
open scoped Matrix Classical Pointwise
open PadicHodge CharactersWithLocalConditions AutomorphyLiftingStatement TensorProductLifting
set_option linter.unusedSectionVars false
noncomputable section
namespace WeilDeligneTheory.A
variable {l : ℕ} [Fact l.Prime] {k k' : Fld} {P : Ideal Zb} {H : Subgroup G}

theorem isRep_rankOne_iff_isWeilCharacter {a : G → (Ol l)ˣ} : IsRep H (r1 a) ↔ TensorProductLifting.IsCh H a := by
  rw [isRep_diagonalCharacters_iff]; exact ⟨fun h => h 0, fun h _ => h⟩
def integralCyclotomicCharacter₂ (l : ℕ) [Fact l.Prime] : G →* (Ol l)ˣ :=
  MonoidHom.toHomUnits
    { toFun := fun g => (eps_res g).choose
      map_one' := Subtype.ext (by rw [(eps_res 1).choose_spec.1]; exact GaloisComparison.eps_one l)
      map_mul' := fun a b => Subtype.ext (by
        rw [MulMemClass.coe_mul, (eps_res _).choose_spec.1, (eps_res _).choose_spec.1,
          (eps_res _).choose_spec.1, GaloisComparison.eps_mul]) }
def uq (l : ℕ) [Fact l.Prime] : (Ol l)ˣ →* (Ql l)ˣ := Units.map (algebraMap (Ol l) (Ql l)).toMonoidHom
theorem coe_integralUnit_inclusion (x : (Ol l)ˣ) : (uq l x : Ql l) = ((x : Ol l) : Ql l) := rfl
theorem uq_injective : Function.Injective (uq l) := fun _ _ h =>
  Units.ext (Subtype.ext (congrArg Units.val h))
theorem coe_integralCyclotomicCharacter (g : G) : ((integralCyclotomicCharacter₂ l g : Ol l) : Ql l) = eps l g := (eps_res g).choose_spec.1
theorem isWeilCharacter_mul {a b : G → (Ol l)ˣ} (ha : TensorProductLifting.IsCh H a) (hb : TensorProductLifting.IsCh H b) : TensorProductLifting.IsCh H fun g => a g * b g :=
  ⟨fun x hx y hy => by simp only [ha.1 x hx y hy, hb.1 x hx y hy, mul_mul_mul_comm],
    (ha.2.mul hb.2).congr fun g _ => by simp⟩
theorem isWeilCharacter_zpow {a : G → (Ol l)ˣ} (ha : TensorProductLifting.IsCh H a) (e : ℤ) : TensorProductLifting.IsCh H fun g => a g ^ e :=
  ⟨fun x hx y hy => by simp only [ha.1 x hx y hy, mul_zpow],
    (ha.2.zpow₀ e fun g _ => .inl (uq l (a g)).ne_zero).congr fun g _ => by
      simp only [← coe_integralUnit_inclusion, map_zpow, Units.val_zpow_eq_zpow_val]⟩
theorem isWeilCharacter_inv {a : G → (Ol l)ˣ} (ha : TensorProductLifting.IsCh H a) : TensorProductLifting.IsCh H fun g => (a g)⁻¹ := by
  simpa using isWeilCharacter_zpow ha (-1)
theorem isWeilCharacter_integralCyclotomicCharacter : TensorProductLifting.IsCh H (integralCyclotomicCharacter₂ l) :=
  ⟨fun x _ y _ => map_mul _ x y, by simp only [coe_integralCyclotomicCharacter]; exact (GaloisComparison.eps_cont l).continuousOn⟩
theorem isWeilCharacter_conj {H' : Subgroup G} {a a' : G → (Ol l)ˣ} (ha : TensorProductLifting.IsCh H a) (s : G)
    (h : ∀ g ∈ H', s⁻¹ * g * s ∈ H) (e : ∀ g ∈ H', a' g = a (s⁻¹ * g * s)) : TensorProductLifting.IsCh H' a' :=
  ⟨fun x hx y hy => by
    rw [e x hx, e y hy, e _ (mul_mem hx hy), ← ha.1 _ (h x hx) _ (h y hy)]; congr 1; group,
    (ha.2.comp (f := fun g => s⁻¹ * g * s) (by fun_prop) h).congr fun g hg => by simp [e g hg]⟩
theorem hom_conj {a : G → (Ol l)ˣ} (ha : IsHom H a) {s g : G} (hs : s ∈ H) (hg : g ∈ H) :
    a (s⁻¹ * g * s) = a g := by
  rw [ha _ (mul_mem (inv_mem hs) hg) _ hs, ha _ (inv_mem hs) _ hg, ha.inv hs]; simp [mul_comm]

theorem max_smul (h : P.IsMaximal) (s : G) : (s • P).IsMaximal :=
  Ideal.map_isMaximal_of_equiv (MulSemiringAction.toRingEquiv G Zb s)
theorem pullback_diagonal_eq_diagonal {n} (j : Qb →+* Ql l) (ψ : Fin n → G → (Ol l)ˣ) :
    localPullbackRep j (TensorProductLifting.dg ψ) = dgL fun i γ => uq l (ψ i (PadicHodge.res j γ)) := by
  funext γ; ext a b
  simp [localPullbackRep, gen, dgL, diagonalCharacters_val₂, Matrix.diagonal_apply, coe_integralUnit_inclusion]; split_ifs <;> simp
theorem pullback_rankOne_val (j : Qb →+* Ql l) (a : G → (Ol l)ˣ) (γ) (x y) :
    (localPullbackRep j (r1 a) γ).val x y = (uq l (a (PadicHodge.res j γ)) : Ql l) := by
  rw [pullback_diagonal_eq_diagonal, Subsingleton.elim x y]; simp [dgL]

variable (hX : T.Trans l) (hL : T.HodgeTateDeRhamProperties l)
include hX hL
theorem cris_conj {a a' : G → (Ol l)ˣ} (h : cris 1 l k P (r1 a)) (s : G) (hk : FiniteDimensional ℚ k')
    (hs : ∀ g ∈ AutomorphyLiftingStatement.loc k' (s • P), s⁻¹ * g * s ∈ Gal k)
    (e : ∀ g ∈ AutomorphyLiftingStatement.loc k' (s • P), a' g = a (s⁻¹ * g * s)) : cris 1 l k' (s • P) (r1 a') := by
  have hs' : ∀ g ∈ AutomorphyLiftingStatement.loc k' (s • P), s⁻¹ * g * s ∈ AutomorphyLiftingStatement.loc k P := fun g hg =>
    ⟨mem_Dec_smul.1 hg.1, hs g hg⟩
  refine ⟨⟨hk, max_smul h.1.2.1 s, Same.nat (k := ⊥) ⟨s, Gal_bot s, rfl⟩ h.1.2.2.1,
    isRep_rankOne_iff_isWeilCharacter.2 (isWeilCharacter_conj (isRep_rankOne_iff_isWeilCharacter.1 h.1.2.2.2) s hs' e)⟩, fun j hj => ?_⟩
  let j' : Qb →+* Ql l := j.comp (s : Qb →+* Qb)
  have hj' : Ind j' P := fun x => by
    rw [← Ideal.smul_mem_pointwise_smul_iff (a := s), hj]; rfl
  have r := S.res_conj (j := j) (j' := j') (g := s) fun _ => rfl
  refine (hL.res 1 _ _ _ _ 1 1 (hX.op _ j k' hj hk).1 (fun g hg => ?_) fun g hg => ?_).1 (h.2 j' hj')
  · simp only [inv_one, one_mul, mul_one, localGaloisComap, Subgroup.mem_comap, r]; exact hs' _ hg
  · ext x y
    simp only [inv_one, one_mul, mul_one, pullback_rankOne_val, r, e _ hg]
theorem cris_mul {a b : G → (Ol l)ˣ} (h : cris 1 l k P (r1 a)) (h' : cris 1 l k P (r1 b)) :
    cris 1 l k P (r1 fun g => a g * b g) := by
  refine ⟨⟨h.1.1, h.1.2.1, h.1.2.2.1, isRep_rankOne_iff_isWeilCharacter.2 (isWeilCharacter_mul (isRep_rankOne_iff_isWeilCharacter.1 h.1.2.2.2) (isRep_rankOne_iff_isWeilCharacter.1 h'.1.2.2.2))⟩, fun j hj => ?_⟩
  refine (hL.tens 1 1 _ _ _ _ fun g _ => ?_).1 (h.2 j hj) (h'.2 j hj)
  ext x y
  simp [pullback_rankOne_val]
theorem cris_inv {a : G → (Ol l)ˣ} (h : cris 1 l k P (r1 a)) : cris 1 l k P (r1 fun g => (a g)⁻¹) := by
  refine ⟨⟨h.1.1, h.1.2.1, h.1.2.2.1, isRep_rankOne_iff_isWeilCharacter.2 (isWeilCharacter_inv (isRep_rankOne_iff_isWeilCharacter.1 h.1.2.2.2))⟩, fun j hj => ?_⟩
  refine (hL.dual 1 _ _ _ fun g _ => ?_).1 (h.2 j hj)
  rw [pullback_diagonal_eq_diagonal, pullback_diagonal_eq_diagonal]
  ext x y
  simp [dgL, Subsingleton.elim x y]
theorem cris_tw {a : G → (Ol l)ˣ} (h : cris 1 l k P (r1 a)) (e : ℤ) :
    cris 1 l k P (r1 fun g => integralCyclotomicCharacter₂ l g ^ e * a g) := by
  refine ⟨⟨h.1.1, h.1.2.1, h.1.2.2.1, isRep_rankOne_iff_isWeilCharacter.2 (isWeilCharacter_mul (isWeilCharacter_zpow isWeilCharacter_integralCyclotomicCharacter e) (isRep_rankOne_iff_isWeilCharacter.1 h.1.2.2.2))⟩, fun j hj => ?_⟩
  refine (hL.twist 1 _ _ _ e fun g _ => ?_).1 (h.2 j hj)
  ext x y
  simp [pullback_rankOne_val, coe_integralUnit_inclusion, coe_integralCyclotomicCharacter, hX.eps]
theorem cris_unr {a : G → (Ol l)ˣ} (h : Loc l k P (r1 a)) (e : ∀ g ∈ LocalInertiaGroup k P, a g = 1) : cris 1 l k P (r1 a) := by
  refine ⟨h, fun j hj => (hL.unr 1 _ _ ((hX.rep 1 P j k _ hj h.1).1 h.2.2.2) fun g hg d => ?_).1⟩
  ext x y
  rw [pullback_rankOne_val, e _ ⟨(hX.ine P j g hj).2 d, hg.2⟩, Subsingleton.elim x y]; simp
theorem crystalline_of_eq_on_inertia {a b : G → (Ol l)ˣ} (h : cris 1 l k P (r1 b)) (ha : TensorProductLifting.IsCh (AutomorphyLiftingStatement.loc k P) a)
    (e : ∀ g ∈ LocalInertiaGroup k P, a g = b g) : cris 1 l k P (r1 a) := by
  have := cris_mul hX hL (cris_unr hX hL (a := fun g => a g * (b g)⁻¹) ⟨h.1.1, h.1.2.1, h.1.2.2.1,
    isRep_rankOne_iff_isWeilCharacter.2 (isWeilCharacter_mul ha (isWeilCharacter_inv (isRep_rankOne_iff_isWeilCharacter.1 h.1.2.2.2)))⟩ fun g hg => by simp [e g hg]) h
  simpa using this
end WeilDeligneTheory.A
end
end
