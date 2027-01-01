import GaussianModel.Foundations.Laurent.RichFields.ExchangeableElements
import GaussianModel.Foundations.Laurent.Limits.UltrapowerDescent
import GaussianModel.Foundations.Laurent.Limits.UltrapowerScalars
import GaussianModel.Foundations.Laurent.OperatorCorrespondence.Ultrapower

noncomputable section
namespace GaussianFoundations.Laurent
open Lin.Sub Function Filter Topology Set
open Galois (SubField SitedFieldEmbedding)
open Inertia (Rich IsScalars)

variable {F L L' : Lin} [Tensor F] [Tensor L] [Tensor L'] {ι E R Ω : Type} [Finite ι] [OpField E] [OpField R] [Field Ω] {X : L.Sub ι} {φ : SitedFieldEmbedding F L}

abbrev twoIndices : Filter (ℕ × ℕ) := (hyperfilter ℕ).1 ×ˢ (hyperfilter ℕ).1

def steady (σ : ℕ → SitedFieldEmbedding L L') : SubField L :=
  ⟨asymptotic twoIndices (fun p => (σ p.1).toEmb) fun p => (σ p.2).toEmb, closed_asymptotic _ _ _, by simp [asymptotic]⟩

def Bounded (φ : SitedFieldEmbedding F L) (X : L.Sub ι) : Prop :=
  ∀ ⦃R : Type⦄ [OpField R] (σ : ℕ → SitedFieldEmbedding L (lin R)), (∀ n, (σ n).comp φ = (σ 0).comp φ) → steady σ X

variable [Complete F]

variable (F E) in
structure Envelope where
  emb : SitedFieldEmbedding F (lin E)
  mem {ι : Type} [Finite ι] {X : (lin E).Sub ι} : Bounded emb X → emb.range X

namespace Envelope
variable (V : Envelope F E) {x : E} {ω : Ω →+* Op F}

def Agree (σ : ℕ → E →ₒ R) : Prop := ∀ m n x, σ m (V.emb.ops x) = σ n (V.emb.ops x)

variable (s : IsScalars ω)

def scalar : Ω →+* Scalar E := (V.emb.ops.comp ω).codRestrict (lying _ ∅) fun x => Lies.of_fixed fun g =>
  (ops_smul g).symm.trans (congrArg V.emb.ops ((s _).1 ⟨x, rfl⟩ g))

@[simp] theorem algebraMap_scalar (c) : algebraMap _ E (V.scalar s c) = V.emb.ops (ω c) := rfl

variable [Rich F]

variable (Λ : Ultra (hyperfilter ℕ) (fun _ => F) L) [Λ.Termwise]

variable (F)

variable {F}

end GaussianFoundations.Laurent.Envelope
