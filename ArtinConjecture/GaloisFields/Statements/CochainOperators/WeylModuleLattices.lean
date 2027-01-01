import Mathlib
import ArtinConjecture.GaloisFields.Families.Statements.Defs
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix
open scoped Classical
noncomputable section
namespace ArtinGalois.Fam
open DworkFamily.St (Fld Qb Zb Ql)

def inverseTransposeHom₄ {n : Type} [Fintype n] [DecidableEq n] {R : Type} [CommRing R] : GL n R →* GL n R where
  toFun X := ⟨(X⁻¹).valᵀ, X.valᵀ, by rw [← Matrix.transpose_mul]; simp, by rw [← Matrix.transpose_mul]; simp⟩
  map_one' := Units.ext (by simp)
  map_mul' X Y := Units.ext (by simp [_root_.mul_inv_rev, Matrix.transpose_mul])

section weyl
abbrev TensorModelFactor (L : Type) [Field L] (n m : ℕ) (j : Fin m ⊕ Unit) : Type := Sum.elim (fun _ => Fin n → L) (fun _ => L) j
instance tensorFactor_addCommGroup (L : Type) [Field L] (n m : ℕ) : ∀ j, AddCommGroup (TensorModelFactor L n m j)
  | .inl _ => inferInstanceAs (AddCommGroup (Fin n → L))
  | .inr _ => inferInstanceAs (AddCommGroup L)
instance tensorFactor_module (L : Type) [Field L] (n m : ℕ) : ∀ j, Module L (TensorModelFactor L n m j)
  | .inl _ => inferInstanceAs (Module L (Fin n → L))
  | .inr _ => inferInstanceAs (Module L L)
abbrev TensorPowerDetModel (L : Type) [Field L] (n m : ℕ) : Type := PiTensorProduct L (TensorModelFactor L n m)
def tensorPowerDetRep (L : Type) [Field L] (n m k : ℕ) : Representation L (GL (Fin n) L) (TensorPowerDetModel L n m) :=
  (PiTensorProduct.mapMonoidHom (R := L) (s := TensorModelFactor L n m)).comp (MonoidHom.pi fun j : Fin m ⊕ Unit => match j with
    | .inl _ => (Matrix.toLinAlgEquiv' (R := L) (n := Fin n)).toRingEquiv.toMonoidHom.comp (Units.coeHom _)
    | .inr _ => (Algebra.lsmul L L L).toRingHom.toMonoidHom.comp
        ((Units.coeHom L).comp ((zpowGroupHom (-(k : ℤ))).comp Matrix.GeneralLinearGroup.det)))
def TensorPowerLattice (L : Type) [Field L] (n m : ℕ) (O : Subring L) : Submodule O (TensorPowerDetModel L n m) :=
  Submodule.span O {x | ∃ f : ∀ j, TensorModelFactor L n m j, (∀ (q : Fin m) (r : Fin n), (show Fin n → L from f (.inl q)) r ∈ O) ∧
    (show L from f (.inr ())) ∈ O ∧ x = PiTensorProduct.tprod L f}
structure WeylData (L : Type) [Field L] [CharZero L] (n : ℕ) (a : Fin n → ℤ) where
  m : ℕ
  k : ℕ
  S : Submodule L (TensorPowerDetModel L n m)
  rat : S = Submodule.span L ((S : Set (TensorPowerDetModel L n m)) ∩ Submodule.span ℚ (TensorPowerLattice L n m (algebraMap ℚ L).range : Set (TensorPowerDetModel L n m)))
  stab : ∀ g, ∀ x ∈ S, tensorPowerDetRep L n m k g x ∈ S
  irr : ∀ S' : Submodule L (TensorPowerDetModel L n m), S' ≤ S → (∀ g, ∀ x ∈ S', tensorPowerDetRep L n m k g x ∈ S') → S' = ⊥ ∨ S' = S
  v : TensorPowerDetModel L n m
  vS : v ∈ S
  ne : v ≠ 0
  lw : ∀ b : GL (Fin n) L, (∀ i j, i < j → b.val i j = 0) → tensorPowerDetRep L n m k b v = (∏ i, b.val i i ^ a i) • v
variable {L : Type} [Field L] [CharZero L]
def WeylData.ξ {n : ℕ} {a : Fin n → ℤ} (W : WeylData L n a) : Representation L (GL (Fin n) L) (TensorPowerDetModel L n W.m) :=
  tensorPowerDetRep L n W.m W.k
def WeylData.lat {n : ℕ} {a : Fin n → ℤ} (W : WeylData L n a) (O : Subring L) : Submodule O (TensorPowerDetModel L n W.m) :=
  Submodule.span O {x | x ∈ W.S ∧ x ∈ TensorPowerLattice L n W.m O}
end weyl

section lattice
variable {B : Base} (D : Datum B)
abbrev PlP : Type := {w : RamanujanSelberg.Pl D.K // (B.p : 𝓞 D.K) ∈ w.asIdeal}
abbrev Fac : Type := Σ w : PlP D, {σ : w.1.adicCompletion D.K →+* Ql B.p // Continuous σ}
variable {D}
def Fac.res (i : Fac D) : D.K →+* Ql B.p := i.2.1.comp (algebraMap D.K (i.1.1.adicCompletion D.K))
def Fac.tau (i : Fac D) : D.F →+* Ql B.p := rs D.hFK i.res
def Fac.Up (i : Fac D) : Prop := D.Above i.res i.tau
variable (D)
abbrev PadicGeneralLinearProduct : Type := ∀ w : PlP D, GL (Fin D.N) (w.1.adicCompletion D.K)
abbrev LowestWeightDataChoice (lam : RegularWeightTuple D) : Type := ∀ τ : D.F →+* Ql B.p, WeylData (Ql B.p) D.N (lam.l τ)
variable {D}
abbrev AmbientWeightTensorSpace {lam : RegularWeightTuple D} (W : LowestWeightDataChoice D lam) : Type := PiTensorProduct (Ql B.p) fun i : Fac D => TensorPowerDetModel (Ql B.p) D.N (W i.tau).m
end lattice
end ArtinGalois.Fam

namespace ArtinGalois.Fam
open DworkFamily.St (Fld Qb Zb Ql)
section levels
variable {B : Base} (D : Datum B)
def atW (w : RamanujanSelberg.Pl D.K) : FiniteAdelicGL₁₁ D →* GL (Fin D.N) (w.adicCompletion D.K) :=
  Matrix.GeneralLinearGroup.map (RestrictedProduct.evalRingHom _ w)
end levels

end ArtinGalois.Fam

namespace ArtinGalois.Fam
open DworkFamily.St (Fld Qb Zb Ql)
section descent
variable {B : Base} {D : Datum B}
def sT {L : Type} [Field L] {n m : ℕ} (s : L →+* L) (f : ∀ j, TensorModelFactor L n m j) : ∀ j, TensorModelFactor L n m j
  | .inl q => (show Fin n → L from fun r => s ((show Fin n → L from f (.inl q)) r))
  | .inr _ => (show L from s (show L from f (.inr ())))
end descent

section CoefficientModules
variable {B : Base} (D : Datum B)
def pPart (u : FiniteAdelicGL₁₁ D) : PadicGeneralLinearProduct D := fun w => atW D w.1 u
variable {D}
variable (D)
end CoefficientModules
end ArtinGalois.Fam

namespace ArtinGalois.Fam
open DworkFamily.St (Fld Qb Zb Ql AbsGaloisRat)
open CategoryTheory
section ops
variable {B : Base} (D : Datum B)
variable {R M : Type} [CommRing R] [AddCommGroup M] [Module R M]
def Rep.fn {U : Subgroup (FiniteAdelicGL₁₁ D)} {ρ : Representation R U M} (ψ : Rep.of (EquivariantFunctionsRep D U ρ) ⟶ Rep.of (EquivariantFunctionsRep D U ρ)) :
    Fu D U ρ → Fu D U ρ := fun f => ψ.hom.toLinearMap f
end ops
end ArtinGalois.Fam

namespace ArtinGalois.Fam
open DworkFamily.St (Fld Qb Zb Ql AbsGaloisRat)
open CategoryTheory
section maops
variable {B : Base} (D : Datum B)
def gRes (γ : AbsGaloisRat) (hγ : GalK D γ) : D.K →+* D.K where
  toFun x := ⟨γ (x : Qb), hγ.2 (x : Qb) x.2⟩
  map_one' := Subtype.ext (by simp)
  map_mul' x y := Subtype.ext (by simp)
  map_zero' := Subtype.ext (by simp)
  map_add' x y := Subtype.ext (by simp)
def FixesBaseFieldPointwise (γ : AbsGaloisRat) : Prop := ∀ x ∈ B.E, γ x = x
def gK (γ : AbsGaloisRat) (hγ : GalK D γ) : GL (Fin D.N) D.K →* GL (Fin D.N) D.K :=
  if FixesBaseFieldPointwise (B := B) γ then Matrix.GeneralLinearGroup.map (gRes D γ hγ) else inverseTransposeHom₄.comp (Matrix.GeneralLinearGroup.map (gRes D γ hγ))
def gA (a : FiniteAdeleRing (𝓞 D.K) D.K ≃+* FiniteAdeleRing (𝓞 D.K) D.K) (γ : AbsGaloisRat) : FiniteAdelicGL₁₁ D →* FiniteAdelicGL₁₁ D :=
  if FixesBaseFieldPointwise (B := B) γ then Matrix.GeneralLinearGroup.map (a : _ →+* _) else inverseTransposeHom₄.comp (Matrix.GeneralLinearGroup.map (a : _ →+* _))
end maops
end ArtinGalois.Fam
