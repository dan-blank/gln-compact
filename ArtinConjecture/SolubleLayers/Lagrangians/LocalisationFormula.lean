import ArtinConjecture.SolubleLayers.Lagrangians.TateCupProduct
import ArtinConjecture.SolubleLayers.Lagrangians.Inert
set_option linter.unusedSectionVars false
noncomputable section
namespace ArtinSoluble.T
open Finset Cup Weil TensorProduct Function
variable {R ι : Type} [CommRing R] [LinearOrder ι] {n b : ℕ}

namespace Cup
variable {U M : ι → Type} {N : Type} [∀ q, CommGroup (U q)] [∀ q, AddCommGroup (M q)] [∀ q, Module R (M q)] [AddCommGroup N] [Module R N]
  (S : ∀ q, Representation R (U q) (M q)) (ζ : ∀ q, U q) {Q : Finset ι} (Λ : MultilinearMap R (fun q : Q => M q) N)
def orbit (y : ∀ q, M q) (g : ∀ q, U q) : N := Λ fun q => S q (g q) (y q)
variable (n) in
def tate (y : ∀ q, M q) : N := cup n (fun q => Pi.mulSingle q (ζ q)) Q.sort (orbit S Λ y)
def Invariant : Prop := ∀ y : ∀ q, M q, orbit S Λ y ζ = Λ fun q => y q

variable {S ζ Λ}
lemma Invariant.stab (h : Invariant S ζ Λ) (y : ∀ q, M q) : ζ ∈ stab (orbit S Λ y) := fun g =>
  Eq.trans (by rw [mul_comm]; simp [orbit]) (h fun q => S q (g q) (y q))
lemma Invariant.prod (h : Invariant S ζ Λ) (y : ∀ q, M q) : ∏ q ∈ Q, Pi.mulSingle q (ζ q) ∈ Cup.stab (orbit S Λ y) := fun g =>
  Eq.trans (congrArg Λ (funext fun a => by simp [Finset.prod_pi_mulSingle])) (h.stab y g)

end Cup

variable (R n b) in
structure Vertex where
  (F W V E Ω Ω' : Type)
  [field : Field F] [star : StarRing F] [fin : Fintype F] [quad : Quad F]
  [w1 : AddCommGroup W] [w2 : Module F W] [w3 : Herm F W] [w4 : Fintype W]
  [v1 : AddCommGroup V] [v2 : Module F V] [v3 : Herm F V] [v4 : Fintype V]
  [e1 : AddCommGroup E] [e2 : Module F E] [e3 : Herm F E] [e4 : Fintype E]
  [o1 : AddCommGroup Ω] [o2 : Module R Ω] [o3 : AddCommGroup Ω'] [o4 : Module R Ω']
  hW : Module.finrank F W = 2 * b + 1
  hV : Module.finrank F V = 2 * b + 1
  T : Tens F W V E
  ψ : Psi F R
  ζ : unitary F
  order : orderOf ζ = n
  H : Heis E Ω ψ
  H' : Heis W Ω' ψ
  a : unitary F → Ω
  a' : unitary F → Ω'
  ha : Cocycle H.S a
  ha' : Cocycle H'.S a'
  k : ℕ
  r : Fin k → MaximalIsotropic F (V × F)
  reps : Weil.IsReps (Weil.refl V ζ) r
attribute [instance] Vertex.field Vertex.star Vertex.fin Vertex.quad Vertex.w1 Vertex.w2 Vertex.w3 Vertex.w4 Vertex.v1 Vertex.v2
  Vertex.v3 Vertex.v4 Vertex.e1 Vertex.e2 Vertex.e3 Vertex.e4 Vertex.o1 Vertex.o2 Vertex.o3 Vertex.o4

namespace Vertex
open scoped Classical
variable (D : Vertex R n b)
def h : D.Ω := hvec D.T D.H (∑ t, D.a t)
def act (first : Prop) [Decidable first] : Representation R (unitary D.F) (D.Ω ⊗[R] D.Ω') :=
  (D.H.tensor D.H').snd.S.comp (if first then .id _ else invMonoidHom)
end Vertex

variable (R n b) in
structure Locus (Q J : Finset ι) where
  D : ι → Vertex R n b
  ϑ₁ : MultilinearMap R (fun q : J => (D q).Ω') R
  ϑ₂ : MultilinearMap R (fun q : ↥(Q \ J) => (D q).Ω') R
  inv₁ : Invariant (fun q => (D q).H'.S) (fun q => (D q).ζ) ϑ₁
  inv₂ : Invariant (fun q => (D q).H'.S) (fun q => (D q).ζ) ϑ₂
  norm₁ : tate n (fun q => (D q).H'.S) (fun q => (D q).ζ) ϑ₁ (fun q => (D q).a' (D q).ζ) = 1
  norm₂ : tate n (fun q => (D q).H'.S) (fun q => (D q).ζ) ϑ₂ (fun q => (D q).a' (D q).ζ) = 1
  Λ : MultilinearMap R (fun q : Q => (D q).Ω ⊗[R] (D q).Ω') (⨂[R] q : Q, (D q).Ω)
  Λ_tmul : ∀ (x : ∀ q, (D q).Ω) (y : ∀ q, (D q).Ω'),
    Λ (fun q => x q ⊗ₜ y q) = (ϑ₁ (fun q => y q) * ϑ₂ fun q => y q) • PiTensorProduct.tprod R fun q : Q => x q

variable {A : Type} [Ring A] {P₂ P₁ : Finset ι → A}
end ArtinSoluble.T
