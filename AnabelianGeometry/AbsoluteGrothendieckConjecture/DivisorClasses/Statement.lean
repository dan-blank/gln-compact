import AnabelianGeometry.AbsoluteGrothendieckConjecture.DivisorClasses.PicardReduction

namespace AbsoluteGrothendieck.CurvePicardCorrespondences
open AbsoluteGrothendieck.ResiduesAndForms.C.Res
open AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch (ord deg Dv IsRiemannGenus)
open AbsoluteGrothendieck.ClassGroupPTorsion (Fb)
open AbsoluteGrothendieck.LocalLinesDensityOne (Kb AbsGaloisGroup₂)
open AbsoluteGrothendieck.L0 (Qb)
noncomputable section

def Adm {k k' : Type} [Field k] [Field k'] {X : Cv k} {Z : Cv k'} (a : X.F →+* Z.F) : Prop :=
  (∃ τ : k → k', Semi (X := X) (Y := Z) τ a) ∧ Transcendental k' (a (algebraMap (RatFunc k) X.F RatFunc.X))

def ClassStatement : Prop := ∀ (k : Type) [Field k] [IsAlgClosed k] (X : Cv k),
  (∀ x : J X, ∃ D : Dv k X.F, Rep x D) ∧ (∀ D : Dv k X.F, deg D = 0 ↔ ∃ x : J X, Rep x D) ∧
  (∀ f : X.F, f ≠ 0 → ∃ D : Dv k X.F, IsDiv X f D) ∧
  (∀ (x y : J X) (D E : Dv k X.F), Rep x D → Rep y E → Rep (x + y) (D + E) ∧ Rep (-x) (-D) ∧
    (x = y ↔ ∃ f : X.F, IsDiv X f (D - E))) ∧
  ∀ (x : J X) (D : Dv k X.F) (n : ℤ), Rep x D → Rep (n • x) (n • D)
def PullbackProperties : Prop := ∀ (k k' : Type) [Field k] [IsAlgClosed k] [Field k'] [IsAlgClosed k'] (X : Cv k) (Z : Cv k')
    (a : X.F →+* Z.F), Adm a → IsPull a (pull a) ∧ (∀ E : Dv k X.F, ∃! D : Dv k' Z.F, Pull a E D) ∧
  (∀ (f : X.F) (E : Dv k X.F) (D : Dv k' Z.F), IsDiv X f E → Pull a E D → IsDiv Z (a f) D) ∧
  ∀ (k'' : Type) [Field k''] [IsAlgClosed k''] (U : Cv k'') (b : Z.F →+* U.F), Adm b →
    Adm (b.comp a) ∧ pull (b.comp a) = (pull b).comp (pull a)
def ActionOnCurveDatum : Prop := ∀ (k : Type) [Field k] [IsAlgClosed k] (X : Cv k), aJ (1 : RingAut X.F) = AddMonoidHom.id (J X) ∧
  ∀ (τ : k ≃+* k) (σ : RingAut X.F), Semi (X := X) (Y := X) τ σ →
    Adm (X := X) (Z := X) (σ : X.F ≃+* X.F).toRingHom ∧
    ∀ (τ' : k ≃+* k) (σ' : RingAut X.F), Semi (X := X) (Y := X) τ' σ' → aJ (σ * σ') = (aJ σ).comp (aJ σ')
end
end AbsoluteGrothendieck.CurvePicardCorrespondences
