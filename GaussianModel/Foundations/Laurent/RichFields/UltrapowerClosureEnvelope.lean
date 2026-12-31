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

theorem steady_apply {σ : ℕ → SitedFieldEmbedding L L'} : steady σ X ↔ Tendsto (fun p => dist (σ p.1 X) (σ p.2 X)) twoIndices (𝓝 0) := .rfl

def Bounded (φ : SitedFieldEmbedding F L) (X : L.Sub ι) : Prop :=
  ∀ ⦃R : Type⦄ [OpField R] (σ : ℕ → SitedFieldEmbedding L (lin R)), (∀ n, (σ n).comp φ = (σ 0).comp φ) → steady σ X

theorem Bounded.image (h : Bounded φ X) (ψ : SitedFieldEmbedding L L') {φ'} (e : ψ.comp φ = φ') : Bounded φ' (ψ X) := e ▸ fun _ _ σ => h fun n => (σ n).comp ψ

variable [Complete F]

variable (F E) in
structure Envelope where
  emb : SitedFieldEmbedding F (lin E)
  mem {ι : Type} [Finite ι] {X : (lin E).Sub ι} : Bounded emb X → emb.range X

namespace Envelope
variable (V : Envelope F E) {x : E} {ω : Ω →+* Op F}

def Agree (σ : ℕ → E →ₒ R) : Prop := ∀ m n x, σ m (V.emb.ops x) = σ n (V.emb.ops x)

theorem mem_of_steady {X : (lin E).Sub ι} (h : ∀ ⦃R : Type⦄ [OpField R] ⦃σ : ℕ → E →ₒ R⦄, V.Agree σ → steady (fun n => (σ n).toLin) X) : V.emb.range X :=
  V.mem fun R _ σ a => by
    choose s e using fun n => OpHom.exists_toLin (σ n)
    obtain rfl := funext e
    exact h fun m n x => by simpa using congr($((a m).trans (a n).symm).ops x)

variable (s : IsScalars ω)

def scalar : Ω →+* Scalar E := (V.emb.ops.comp ω).codRestrict (lying _ ∅) fun x => Lies.of_fixed fun g =>
  (ops_smul g).symm.trans (congrArg V.emb.ops ((s _).1 ⟨x, rfl⟩ g))

@[simp] theorem algebraMap_scalar (c) : algebraMap _ E (V.scalar s c) = V.emb.ops (ω c) := rfl

variable [Rich F]

open AlgClosure in
def closure (a : Galois.IsClosure (⊤ : SubField F) ⊤) : Envelope F (AlgClosure E) := ⟨(AlgClosure.emb E).toLin.comp V.emb, by
  set φ := (AlgClosure.emb E).toLin.comp V.emb
  let ρ := (action E).toAction
  have fix : ρ.fixed = _ := OpAction.over_iff.1 (galois E)
  have old d : (ρ d).comp φ = φ := SitedFieldEmbedding.ext fun _ _ _ => ρ.fixed_apply.1 (fix ▸ SitedFieldEmbedding.range_self ..) d
  obtain ⟨N, m⟩ : ∃ N : SubField _, ∀ {ι} [Finite ι] {X : Lin.Sub _ ι}, N X ↔ Bounded φ X :=
    ⟨⨅ (R : Type) (_ : OpField R) (σ : ℕ → SitedFieldEmbedding _ (lin R)) (_ : ∀ n, (σ n).comp φ = (σ 0).comp φ), steady σ, by simp [Bounded]⟩
  obtain ⟨ρ', e⟩ := ρ.exists_induced N.incl fun d _ _ X => N.range_incl.symm ▸ m.2 ((m.1 (N.incl_mem X)).image _ (old d))
  have : ρ'.fixed = φ.range.preimage N.incl := SubField.ext fun ι _ X => by
    simp only [ρ'.fixed_apply, ← N.incl.eq_iff, e, SubField.preimage_apply]
    refine ⟨fun h => ?_, fun ⟨Y, _, e⟩ d => e ▸ congr($(old d) Y)⟩
    obtain ⟨Y, -, e⟩ := fix ▸ ρ.fixed_apply.2 h
    obtain ⟨Z, -, rfl⟩ := V.mem_of_steady (X := Y) fun R _ σ a => by
      have k n : (σ n).toClosure.toLin (N.incl X) = (AlgClosure.emb R).toLin ((σ n).toLin Y) :=
        e ▸ (by simpa only [OpHom.toLin_comp_eq] using! congr($((σ n).toClosure_comp).toLin Y))
      simpa [steady_apply, k] using m.1 (N.incl_mem X) (fun n => (σ n).toClosure.toLin) fun n => Rich.fEmb_ext fun x => by
        rw [← graph_ops, ← graph_ops]; simp [φ, a n 0]
    exact ⟨Z, trivial, e⟩
  exact @fun _ _ _ h => a.2 _ φ N (Galois.isGaloisExt_iff.2 ⟨φ.range_le.2 fun _ _ X => m.2 fun _ _ σ a => tendsto_const_nhds.congr fun p =>
    zero_eq_dist.2 congr($((a p.1).trans (a p.2).symm) X), this ▸ ρ'.isGalois⟩) (m.2 h)⟩

variable (Λ : Ultra (hyperfilter ℕ) (fun _ => F) L) [Λ.Termwise]

variable (F)

variable {F}

end GaussianFoundations.Laurent.Envelope
