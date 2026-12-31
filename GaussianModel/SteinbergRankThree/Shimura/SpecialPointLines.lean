import GaussianModel.SteinbergRankThree.Shimura.ReciprocityLaw
import GaussianModel.SteinbergRankThree.Shimura.WeilGroup.Main
import GaussianModel.SteinbergRankThree.Shimura.WeilGroup.Twist
import GaussianModel.SteinbergRankThree.Shimura.DecompositionGroups.Main
import GaussianModel.SteinbergRankThree.Line.SmallSubfields.Statement
import GaussianModel.SteinbergRankThree.Line.SmallSubfields.Existence
import GaussianModel.SteinbergRankThree.Line.Diagonals.Main

noncomputable section
namespace SteinbergRankThree
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Integers GaussianFoundations.Motives Maass Maass.Adic Half Filter Module

variable [Datum] {Z : Flow} {W : Weil Z} {H : Subgroup Z} {p : ℕ} [Fact p.Prime]

namespace Special
variable (x : Special) {𝕜 : Coef} (h : ∀ i, x.pt.vec i ∈ 𝕜)

include h in
theorem eig_mem (a) : x.eig a ∈ 𝕜.field := by
  have := x.form_incl a 2
  rw [x.pt.vec_two, mul_one, Hs.form_apply] at this
  exact this ▸ sum_mem fun i _ => 𝕜.field.smul_mem (h i)

@[simps base] def embedding : Line.Embedding x.prime 𝕜.field :=
  ⟨x.eig.codRestrict 𝕜.field (x.eig_mem h), ℓ, Nat.one_lt_cast.2 (Fact.out : ℓ.Prime).one_lt, x.norm_eig⟩

@[simp] theorem coe_embedding_pos (a) : ((x.embedding h).pos a : Cl) = x.eig a := rfl

end Special

variable {L K : Lin} [World L] [Tensor K]

variable [Sheaves L] [Places L] {τ : Scale} {𝓦 : AllFields τ L} {L' : Lin} [World L'] {𝒯 𝒱 : Ultrafilter ℕ} {e : ℕ → ℕ+}
  {Λ : ModelUltralimit 𝒯 (fun _ => L) (fun t => e t) L'}

structure Deep.Rational [Complete K] [AdicAction ((τ.stretch 𝒯 e).outer 𝒱) K] (𝔇 : Deep (.stretch Λ fun _ => 𝓦) 𝒱 K) {Θ : Integers.Theta L}
    {N : Cover Θ Z} (𝔽 : SmallField N) where
  ψ : PartialFieldEmb N.field L'
  stretches : Stretches N Λ ψ
  emb : SitedFieldEmbedding 𝔽.field.lin K
  emb_eq {ι : Type} [Finite ι] (X : 𝔽.field.lin.Sub ι) : emb X = 𝔇.hat (udiag 𝒱 L' (ψ (𝔽.field.incl X)))
  W : Weil Z
  isLocal : W.IsLocal N
  isEuler : W.IsEuler N
  γ : GalQ
  isTrue {F : Type} [Field F] [NumberField F] (i : F →+* Qbar) : (W.artin i).IsTrue N (RayClassTheory.primeDiv 𝓦 ((γ : Qbar →+* Qbar).comp i))
  lines : W.HasLines 𝔽.action emb

end SteinbergRankThree
