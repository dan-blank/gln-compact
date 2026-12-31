import GaussianModel.Arakelov.MatrixModules.Values
import GaussianModel.Foundations.Motives.Arithmetic.GaloisFrobenius

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Arakelov
open Filter Function Finset RamanujanBound RamanujanBound.Variety Arakelov.Graded Graded.Mod
open Maass (Scale)
open GaussianFoundations (Site)
open Fintype (card)
open scoped Matrix
variable {τ : Scale} {k R G O K Λ α σ : Type} [CommRing k] [Countable k] [CommRing R] [AddCommGroup G] [Ring O] [Ring K] [Fintype Λ] {X : Variety k} [X.Projective]
  {a b c : X.G} {V : τ → Type} [∀ i, Fintype (V i)] {r : ℕ}

def Forms.single (C : Forms τ R G) : Graded G (τ → R) := ⟨fun a => ⟨⟨⟨{x | C.deg a x}, SumClosed.add (P := C.deg a)⟩, SumClosed.zero (P := C.deg a)⟩, SumClosed.neg (P := C.deg a)⟩, C.one, C.mul⟩

@[simp] theorem Forms.mem_single {C : Forms τ R G} {a x} : x ∈ C.single.deg a ↔ C.deg a x := .rfl

abbrev Forms.Axes.single {C : Forms τ R G} (x : C.Axes r) : C.single.Axes r := ⟨x.cone, x.unit, x.unit_mem, x.val, x.mem, fun _ => .all _⟩

namespace Digit

namespace Frame
variable {d : ℕ} (F : Frame X d)

theorem entries_mat {f : τ → X.A} (h : Admissible f) : Entries Admissible fun i => F.mat (τ.N i • a) (τ.N i • b) (f i) := have ⟨g, h, e⟩ := h
  entries_of (f := fun i => F.mat _ _ (g i)) (digits₂_iff.2 (F.mat_digits _ _ ((ShortDeg.smul .refl a).comp Sigma.fst) ((ShortDeg.smul .refl b).comp Sigma.fst) (h.comp _)))
    (e.mono fun _ => congrArg _) fun _ _ => id

variable {F}
end Frame

variable (X Λ) in
structure Bases where
  {d : ℕ}
  frame : Frame X d
  basis : frame.IsBasis
  indexEmbedding (g : X.G) : UniformIndexEmbedding Λ fun n => frame.V ((n : ℕ) • g)

variable (τ O Λ X) in
structure Sections extends Bases Λ X where
  ρ : Action O (Admissible (τ := τ) (R := k))
  l : Λ ↪ Site

namespace Sections
variable (B : Sections τ O Λ X) (Q : Value O K) {f g : τ → X.A}

abbrev κ (a : X.G) := (B.indexEmbedding a).κ
abbrev place (a : X.G) : Place Λ fun i : τ => B.frame.V (τ.N i • a) := (B.indexEmbedding a).place τ
abbrev op (a b : X.G) (f : ∀ i : τ, Matrix (B.frame.V (τ.N i • a)) (B.frame.V (τ.N i • b)) k) : Matrix (B.κ a) (B.κ b) O := B.ρ.mat B.l (B.place a) (B.place b) f
def mul (a b : X.G) (f : τ → X.A) := B.op a b fun i => B.frame.mat _ _ (f i)

theorem mul_mul (h : (adm τ X).deg (b - a) f) (k : Admissible g) : B.mul a b f * B.mul b c g = B.mul a c (f * g) :=
  (B.ρ.mat_mul _ _ _ (B.frame.entries_mat h.1) (B.frame.entries_mat k)).trans (B.ρ.mat_congr _ _ (h.2.mono fun _ m => B.frame.mat_mul (by simpa [smul_sub] using m) _))

theorem mul_add (h : Admissible f) (k : Admissible g) : B.mul a b (f + g) = B.mul a b f + B.mul a b g :=
  (B.ρ.mat_congr _ _ (.of_forall fun _ => map_add ..)).trans (B.ρ.mat_add _ _ (B.frame.entries_mat h) (B.frame.entries_mat k))

theorem one_mem (a : X.G) : (adm τ X).deg (a - a) 1 := (sub_self a).symm ▸ (adm τ X).one

def top (a : X.G) : Submodule K (B.κ a → Q) := LinearMap.eqLocus (Q.mat (B.mul a a 1)) .id

theorem mul_mem (h : (adm τ X).deg (b - a) f) (m) : Q.mat (B.mul a b f) m ∈ B.top Q b := (Q.mat_mat m).trans (by rw [B.mul_mul h (one_mem b).1, mul_one]; rfl)

structure Free (N : (adm τ X).single.Mod K) where
  app (g : X.G) : N g →ₗ[K] B.κ g → Q
  injective : ∀ a, Injective (app a)
  range : ∀ a, (app a).range = B.top Q a
  comm : ∀ {a b f}, (adm τ X).deg (b - a) f → ∀ m, app b (N.act a b f m) = Q.mat (B.mul a b f) (app a m)

def free : (adm τ X).single.Mod K := .of (B.top Q ·) (fun a b f h => (Q.mat (B.mul a b f)).restrict fun m _ => B.mul_mem Q h m) (fun _ _ m => Subtype.ext m.2)
  (fun _ _ _ _ h k _ => Subtype.ext (by simp [B.mul_add h.1 k.1])) fun _ _ _ _ _ h k _ _ => Subtype.ext (by simp [Q.mat_mat, B.mul_mul h k.1])

end Sections
end Digit
end Arakelov
