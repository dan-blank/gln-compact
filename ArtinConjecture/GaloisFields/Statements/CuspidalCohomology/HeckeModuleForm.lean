import ArtinConjecture.GaloisFields.Statements.CuspidalCohomology.Basic
set_option autoImplicit false
open NumberField IsDedekindDomain Filter
open scoped Classical TensorProduct
noncomputable section
namespace ArtinGalois.CuspidalCohomologyInputs
open ArtinGalois.Fam ArtinGalois.CohomologicalHeckeSystems ArtinGalois.Aut
variable {B : Base} (D : Datum B)
def IsFinPartA (u : FiniteAdelicGL₁₁ D) (h : RamanujanSelberg.G D.K D.N) : Prop :=
  ∀ a b, (h.val a b).1 = (if a = b then 1 else 0) ∧ (h.val a b).2 = u.val a b
def IsLocalHeckeOperator {x : LocalCorrespondence.LF} {n : ℕ} (σ : LocalCorrespondence.Irr x n) (Uw : Subgroup (GL (Fin n) x.K)) (t : GL (Fin n) x.K)
    (T : Fix σ Uw →ₗ[ℂ] Fix σ Uw) : Prop :=
  ∀ v : Fix σ Uw, ((T v : Fix σ Uw) : σ.V) = ∑ᶠ h ∈ MulAction.orbit Uw (t : GL (Fin n) x.K ⧸ Uw), σ.π (Quotient.out h) v
def GenIn : Prop := ∀ (K : Type) [Field K] [NumberField K] (n : ℕ) (φ : RamanujanSelberg.G K n → ℂ) (w : RamanujanSelberg.Pl K) (σ : LocalCorrespondence.Irr (LocalCorrespondence.lf w) n),
  RamanujanSelberg.IsCuspForm φ → Loc w φ σ → σ.Generic
end ArtinGalois.CuspidalCohomologyInputs
