import ArtinConjecture.GaloisFields.Statements.ThetaSystems.FiniteCentralCharacter
import ArtinConjecture.GaloisFields.AutomorphicForms.CuspFormSpan.CentralCharacter
set_option autoImplicit false
open NumberField IsDedekindDomain
open scoped Classical
noncomputable section
namespace ArtinGalois.AutomorphicHeckeAnalysis

theorem sgn_sq {k : Type} [Field k] [NumberField k] (T : Finset (InfinitePlace k)) (w : InfinitePlace k) :
    (if w ∈ T then (-1 : w.Completion) else 1) * (if w ∈ T then -1 else 1) = 1 := by
  split_ifs <;> simp

def signIdele {k : Type} [Field k] [NumberField k] (T : Finset (InfinitePlace k)) : (RamanujanSelberg.Ad k)ˣ where
  val := (show InfiniteAdeleRing k × FiniteAdeleRing (𝓞 k) k from (fun w => if w ∈ T then -1 else 1, 1))
  inv := (show InfiniteAdeleRing k × FiniteAdeleRing (𝓞 k) k from (fun w => if w ∈ T then -1 else 1, 1))
  val_inv := Prod.ext (funext fun w => sgn_sq T w) (mul_one _)
  inv_val := Prod.ext (funext fun w => sgn_sq T w) (mul_one _)

def ClassFieldTheoryConjFixedIdeleIndex : Prop := ∀ (k : DworkFamily.St.Fld) [NumberField k] [IsCMField k] (c : RamanujanSelberg.Ad k ≃+* RamanujanSelberg.Ad k), ArtinGalois.AutomorphicAnalyticInputs.IsConj c →
  ∀ z : (RamanujanSelberg.Ad k)ˣ, c z.val = z.val → ∃ (γ : kˣ) (y : (RamanujanSelberg.Ad k)ˣ) (T : Finset (InfinitePlace k)),
    z = Units.map (algebraMap k (RamanujanSelberg.Ad k)).toMonoidHom γ * (y * Units.map c.toMonoidHom y) * signIdele T

def CentralCharConjNormTrivial : Prop := ArtinGalois.BaseChangeLemmaOfInputs.ConjStd → ∀ (k : DworkFamily.St.Fld) [NumberField k] [IsCMField k] (c : RamanujanSelberg.Ad k ≃+* RamanujanSelberg.Ad k),
  ArtinGalois.AutomorphicAnalyticInputs.IsConj c → ∀ f : RamanujanSelberg.Form k, ArtinGalois.Aut.Polarised f → ∀ (y : (RamanujanSelberg.Ad k)ˣ) g,
    f.φ (RamanujanSelberg.blockScalarDiagonal f.n (y * Units.map c.toMonoidHom y) * g) = f.φ g

end ArtinGalois.AutomorphicHeckeAnalysis
