import GaussianModel.MaassForms.RemoteFields.Point.BlockInequality
import GaussianModel.Foundations.Galois.NormalBasis.FactorExchange

namespace Maass.Remote
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Equiv Set
variable {L Ω M : Lin} [Tensor L] [Tensor Ω] [Tensor M] {ι κ : Type} [Finite ι] [Finite κ] (j : SitedFieldEmbedding L Ω) (i : SitedFieldEmbedding L M) (R : Set Site)

structure Joint (X : Ω.Sub ι) (X' : M.Sub ι) : Prop where
  out (g : Perm Site) : (∀ s ∈ R, g s = s) → Both j i R X X' (perm g X) (perm g X')

namespace Joint
variable {j i R} {X : Ω.Sub ι} {X' : M.Sub ι} {g : Perm Site} {S : Set Site}

theorem both (h : Joint j i R X X') : Both j i R X X' X X' := by simpa using h.out 1 fun _ _ => rfl

protected theorem comap (h : Joint j i R X X') (f : Mat κ ι) : Joint j i R (X.comap f) (X'.comap f) :=
  ⟨fun g r => by simpa using (((h.out g r).comap f).symm.comap f).symm⟩

protected theorem left [IsRich L] (c : R.Countable) (h : Joint j i R X X') (κ : Type) [Finite κ] [Nonempty κ] : Joint j i R (X.left κ) (X'.left κ) :=
  ⟨fun g r => by simpa using (((h.out g r).left c κ).symm.left c κ).symm⟩

protected theorem relImage (h : Joint j i R X X') {Ψ : L.Sub (ι ⊕ κ)} (o : On Rᶜ Ψ) (n : Ψ.comap .inl = ⊥) :
    Joint j i R ((j Ψ).relImage X) ((i Ψ).relImage X') :=
  ⟨fun g r => by simpa using (((h.out g r).relImage o n).symm.relImage (off_perm o r) (by rw [← Hom.map_comap, n]; simp)).symm⟩

variable [Complete L] [IsRich L]

end Joint
end Maass.Remote
