import GaussianModel.SteinbergRankThree.ConstantExtension.PrimeTransport
import GaussianModel.SteinbergRankThree.Shimura.DecompositionGroups.ArtinPullback

namespace SteinbergRankThree.Constants
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Integers GaussianFoundations.Places Maass Filter MeasureTheory
open GaussianFoundations.Ideles (Place)

section
variable {L L' k K M : Lin} [World L] [World L'] [Tensor k] [Complete k] [Tensor K] [Tensor M] {Θ : Integers.Theta L} {Θ' : Integers.Theta L'}
  {Z Z' : Flow} {N : Cover Θ Z}

structure Lift (𝓔 : Enlargement N k K) (m : SitedFieldEmbedding K M) (N' : Cover Θ' Z') where
  hom : Z' →ₜ* Z
  onto : Function.Surjective hom
  pos (z) : Z.pos (hom z) = Z'.pos z
  part : SubField M
  base : SitedFieldEmbedding K part.lin
  incl_base : part.incl.comp base = m
  act : Galois.Action Z' part.lin
  act_base {ι : Type} [Finite ι] (z) (X : K.Sub ι) : act z (base X) = base (𝓔.act (hom z) X)
  emb : SitedFieldEmbedding part.lin L'
  mem {ι : Type} [Finite ι] (X : part.lin.Sub ι) : N'.field (emb X)
  act_emb {ι : Type} [Finite ι] (z) (X : part.lin.Sub ι) : N'.act z (emb X) = emb (act z X)

def push {F : SubField L} (j : PartialFieldEmb F K) (i : SitedFieldEmbedding K M) : PartialFieldEmb F M := (i.toPartialFieldEmb ⊤).comp j fun _ _ _ _ => trivial

@[simp] theorem push_apply {F : SubField L} {ι : Type} [Finite ι] (j : PartialFieldEmb F K) (i : SitedFieldEmbedding K M) (X : L.Sub ι) : push j i X = i (j X) := rfl

def KeepsHeights {F : SubField L} (j : PartialFieldEmb F L') : Prop :=
  ∀ ⦃ι : Type⦄ [Finite ι] ⦃X : L.Sub ι⦄, F X → Bdl X → Bdl (j X) ∧ ht (j X) = ht X

end

end SteinbergRankThree.Constants
