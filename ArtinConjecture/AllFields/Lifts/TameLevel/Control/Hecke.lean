import ArtinConjecture.AllFields.Lifts.TameLevel.Control.ContractingElements
import ArtinConjecture.AllFields.Lifts.TameLevel.TorusAction.TorusOperators
import ArtinConjecture.AllFieldsProofs.HeckeAlgebras.SchwartzHomology.HeckeConvolution
import Mathlib.LinearAlgebra.DirectSum.Finsupp
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
import Mathlib.Algebra.Homology.ConcreteCategory
import ArtinConjecture.AllFieldsProofs.HeckeAlgebras.SchwartzHomology.TorsionImage
import ArtinConjecture.AllFieldsProofs.HeckeAlgebras.SchwartzHomology.TranslationStability
import ArtinConjecture.AllFields.Lifts.Classicality.Control.CongruenceSubgroupHomology
noncomputable section
open CategoryTheory NumberField Filter Topology ArtinAllFieldsProofs.P3_11
open scoped Classical Pointwise
open AdelicSymplecticBasics (Pl Fv)
open ArithmeticGroupCohomology (GLa GLq rationalToAdelicGL₅ localToAdelicGL localComponentGL)
namespace ArtinAllFields.GaloisLifts.TameLevel.TameControl
open Top Top.InductionDescent₂ Classicality₂ Classicality₂.ClassicalControl
open MonoidAlgebra MulAction TensorProduct
variable {K : CharactersWithLocalConditions.Fld} [NumberField K] {O V : Type} [CommRing O] [AddCommGroup V] [Module O V] {p N b : ℕ} [Fact p.Prime] {v : Pl K} {S : Finset (Pl K)}

variable (p K N) in
abbrev Var : Type := {v : Pl K // ¬ Wild p v} × Fin N

def el (S : Finset (Pl K)) (v : Pl K) (i : Fin N) : GL (Fin N) (Fv K v) := if v ∈ S then Loc.diag (tail v i) else UnitaryTraceFormula.tk v N (i + 1)
def ixs (S : Finset (Pl K)) (v : Pl K) (i : Fin N) : Finset (Fin N) := if v ∈ S then .Ici i else {i}
def subst (S : Finset (Pl K)) : MvPolynomial (Var K p N) O →ₐ[O] MvPolynomial (Pl K × Fin N) O := MvPolynomial.bind₁ fun x => ∏ j ∈ ixs S x.1.1 x.2, .X (x.1.1, j)

variable (b S) in
def gen (x : Var K p N) : MonoidAlgebra ℂ (GLa K N) := ArithmeticGroupCohomology.dbl ℂ (localToAdelicGL x.1.1) (lev' p N b S x.1.1) (el S x.1.1 x.2)

theorem sum_mem_hecke {J : ∀ w : Pl K, Subgroup (GL (Fin N) (Fv K w))} {U} (e : J v = U) {I : Type} {s : Finset I} {r : I → GL (Fin N) (Fv K v)} {d}
    (H : ∀ {M : Type} [AddCommGroup M] (F : _ → M), (∀ x, ∀ k ∈ U, F (x * k) = F x) → hs U d F = ∑ x ∈ s, F (r x)) :
    ∑ x ∈ s, single (localToAdelicGL v (r x)) 1 ∈ (ArithmeticGroupCohomology.Level.triv O (ArithmeticGroupCohomology.prodGL J)).hecke := mem_hecke fun k m => by
  subst e
  have kv : localComponentGL v k ∈ J v := Subgroup.mem_iInf.1 m v
  let F (x) := (ArithmeticGroupCohomology.Level.triv O (ArithmeticGroupCohomology.prodGL J)).ideal.mkQ (single (localToAdelicGL v x) 1)
  have hF (x k) (h : k ∈ J v) : F (x * k) = F x := by simp only [F, map_mul, cos _ (loc_mem h)]
  rw [Finset.mul_sum, map_sum, map_sum]
  refine Eq.trans ?_ (H F hF)
  rw [← hs_left hF _ kv, H _ fun x k h => by rw [← mul_assoc, hF _ k h]]
  refine Finset.sum_congr rfl fun x _ => Eq.trans ?_ (cos _ (mul_mem m (inv_mem (loc_mem kv))))
  rw [← comm_loc (y := k * _) (by simp [cmp_loc]), (localToAdelicGL v).map_mul, mul_assoc, inv_mul_cancel_left, single_mul_single, one_mul]

variable {c : Chr K N O} {ι : O →+* ℂ} {a : (ArithmeticGroupCohomology.Level.triv ℂ (Lev' p N b c.S)).Act (MvPolynomial (Var K p N) ℂ)}
  {σ : Representation O (Lev' p N b c.S) V} {τ : GLa K N} {ell : V →ₗ[O] O}

variable (ι a σ τ ell) in
structure Rep' (T : MvPolynomial (Var K p N) O) (x : MonoidAlgebra O (GLa K N)) : Prop where
  off : ∀ h ∈ x.coeff.support, ∀ w, Wild p w → localComponentGL w h = 1
  mem : x ∈ (ArithmeticGroupCohomology.Level.triv O (Off' p N b c.S (Wild p))).hecke
  eq : ∀ (M : Type) [AddCommGroup M] [Module O M] (l) (f : c.ind M), ∀ F ∈ SchwartzLifting.A M _ σ, f.1 = SchwartzLifting.e (Up N (· ∈ c.S)) (Lev' p N b c.S) τ l ell F →
    (torusHeckeAction (subst c.S T) f).1 = SchwartzLifting.e (Up N (· ∈ c.S)) (Lev' p N b c.S) τ l ell (ArithmeticGroupCohomology.transl (V ⊗[O] M) x F)
  dual : a.op (T.map ι) - tr ι x ∈ (ArithmeticGroupCohomology.Level.triv ℂ (Lev' p N b c.S)).ideal

variable (σ τ) in
structure Setup : Prop where
  le : ∀ w, Wild p w → w ∈ c.S
  opn : IsOpen (Lev' p N b c.S : Set (GLa K N))
  triv : ∀ j : Lev' p N b c.S, (∀ w, Wild p w → localComponentGL w j.1 = 1) → σ j = 1
  diag : ∀ w ∈ c.S, localComponentGL w τ ∈ Loc.diag.range
  off : ∀ w ∉ c.S, localComponentGL w τ = 1

namespace Setup
variable (H : Setup σ τ)
include H

theorem keep {x : MonoidAlgebra O (GLa K N)} (off : ∀ h ∈ x.coeff.support, ∀ w, Wild p w → localComponentGL w h = 1) (mem : x ∈ (ArithmeticGroupCohomology.Level.triv O (Off' p N b c.S (Wild p))).hecke)
    (M : Type) [AddCommGroup M] [Module O M] (F) (h : F ∈ SchwartzLifting.A M _ σ) : ArithmeticGroupCohomology.transl (V ⊗[O] M) x F ∈ SchwartzLifting.A M _ σ :=
  ArtinAllFieldsLemmas.HeckeInducedModuleConv.main p _ (Fact.out : p.Prime).ne_zero _ _ _ (mem_tameLevel_iff_isJ H.le) isJt' σ (fun j m => H.triv j fun w => (mem_split.1 m w).1) _ off mem h

theorem const (r : O) : Rep' ι a σ τ ell (.C r) (algebraMap _ _ r) :=
  ⟨fun h m w _ => by rw [Finset.mem_singleton.1 (Finsupp.support_single_subset m), map_one], algebraMap_mem _ r, fun M _ _ l f F m e => by
    rw [subst, MvPolynomial.bind₁_C_right, torusHeckeAction_C, AlgHom.commutes, Module.algebraMap_end_apply, ArtinAllFieldsLemmas.SchwartzHomologyAnnihilation.e_smul _ _ _ closed_Up H.opn _ m, ← e]; rfl,
    by simpa [tr_single] using a.alg (ι r)⟩

theorem mul {s t x y} (h : Rep' ι a σ τ ell s x) (k : Rep' ι a σ τ ell t y) : Rep' ι a σ τ ell (s * t) (x * y) := by
  refine ⟨fun g m w hw => ?_, mul_mem h.2 k.2, fun M _ _ l f F m e => by
    rw [map_mul, map_mul, torusHeckeAction_mul, Module.End.mul_apply]; exact h.3 M l _ _ (H.keep k.1 k.2 M F m) (k.3 M l f F m e), ?_⟩
  · obtain ⟨u, hu, z, hz, rfl⟩ := Finset.mem_mul.1 (support_coeff_mul_subset x y m)
    rw [map_mul, h.1 u hu w hw, k.1 z hz w hw, one_mul]
  have := add_mem (a.mul (t.map ι) (s.map ι)) (add_mem (a.mem (s.map ι) _ k.4) (Ideal.mul_mem_left _ (tr ι y) h.4))
  rwa [sub_mul, mul_sub, sub_add_sub_cancel, sub_add_sub_cancel, ← tr_mul, ← map_mul, mul_comm t] at this

variable (sph : ∀ x, a.op (.X x) = gen b c.S x) (fix : ∀ n : Lev' p N b c.S, n.1 ∈ Up N (· ∈ c.S) → ell ∘ₗ σ n = ell)
include sph fix

end ArtinAllFields.GaloisLifts.TameLevel.TameControl.Setup
