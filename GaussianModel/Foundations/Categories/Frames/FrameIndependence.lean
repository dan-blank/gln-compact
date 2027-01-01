import GaussianModel.Foundations.Categories.Frames.StrictFactors

noncomputable section
namespace GaussianFoundations.Cat.Frames
open CategoryTheory Limits MonoidalCategory Statement Bridge Sorts
variable {S D : Type} [SmallCategory D] [Abelian D] [MonoidalCategory D] [SymmetricCategory D] [Numbers D] [Statement.Rules D] [SmallCategory S]
  [MonoidalCategory S] [SymmetricCategory S] [Preadditive S] [HasFiniteBiproducts S] {ι : S ⥤ D} [ι.Braided] [ι.Additive] [Sorted ι]
  {B Q U V V' : S} {L : Lin} [World L] [Sheaves L] {κ ν : Type} [Finite κ] [Finite ν] {C : Constants L} {I : Type} {A : I → L.Sub Unit}
  (σ : Sections C A) (t : Chart L (ι.obj B))

structure Joint (c : Chart L (ι.obj (V ⊗ B))) (c' : Chart L (ι.obj (V' ⊗ B))) (d : Chart L (ι.obj ((V' ⊗ V) ⊗ B))) : Prop where
  left (s) : ((Pad.left s).beside B).chart d = c
  right (s) : ((Pad.right s).beside B).chart d = c'
  indep {κ ν : Type} [Finite κ] [Finite ν] (X : SumSubobject _ κ) (Y : SumSubobject _ ν) : Indep (c (Pad.right t.spec X)) (c' (Pad.right t.spec Y))

structure Atlas where
  Mem {V : S} (c : Chart L (ι.obj (V ⊗ B))) : Prop
  keeps {V : S} {c} : Mem (V := V) c → Keeps c
  const {κ : Type} [Finite κ] {V : S} {c} {X : SumSubobject _ κ} : Mem (V := V) c → strict ι _ X → C (c X)
  off {κ : Type} [Finite κ] {V : S} {c} (X : SumSubobject _ κ) : Mem (V := V) c → On σ.sitesᶜ (c (Pad.right t.spec X))
  base {κ : Type} [Finite κ] {V : S} {c} (s : Spectator (ι.obj V)) (X : SumSubobject _ κ) : Mem (V := V) c → c (Pad.left s X) = t X
  enough {V : S} : Spectator (ι.obj V) → ∃ (V' : S) (_ : Pad ι V V') (c : _), Mem (V := V') c
  joint {V V' : S} {c c'} : Mem (V := V) c → Mem (V := V') c' → ∃ (e : Chart L (ι.obj (V' ⊗ B))), (∃ d, Mem d ∧ Joint t c e d) ∧ ∃ d, Mem d ∧ Joint t c' e d
  sections {κ : Type} [Finite κ] {V : S} {c} {G : L.Sheaf κ} : Mem (V := V) c → σ.Dom G →
    ∃ Q s d, Mem (V := Q ⊗ V) d ∧ ((Pad.left s).beside B).chart d = c ∧ ∀ k, ∃ Y, strict ι _ Y ∧ d Y = σ.Γ k G

namespace Atlas
variable {σ t} (𝒜 : Atlas σ t)

inductive Frame : Chart L (ι.obj (V ⊗ B)) → Prop
  | mk {V' : S} (p : Pad ι V V') {c} : 𝒜.Mem c → Frame ((p.beside B).chart c)

theorem exists_frame (s : Spectator (ι.obj V)) : ∃ c, 𝒜.Frame (V := V) c := let ⟨_, p, _, m⟩ := 𝒜.enough s; ⟨_, .mk p m⟩

variable {𝒜} {c c' : Chart L (ι.obj (V ⊗ B))} {X : SumSubobject (ι.obj V) κ}

namespace Frame
variable (h : 𝒜.Frame c)
include h

theorem pull (p : Pad ι U V) : 𝒜.Frame ((p.beside B).chart c) := by obtain ⟨q, m⟩ := h; rw [Pad.chart_trans]; exact .mk _ m
theorem keeps : Keeps c := by obtain ⟨p, m⟩ := h; exact Pad.keeps _ (𝒜.keeps m)
theorem const {X : SumSubobject _ κ} (s : strict ι _ X) : C (c X) := by obtain ⟨p, m⟩ := h; rw [Pad.chart_apply]; exact 𝒜.const m (Pad.strict _ s)
theorem off (X : SumSubobject _ κ) : On σ.sitesᶜ (c (Pad.right t.spec X)) := by obtain ⟨p, m⟩ := h; rw [Pad.chart_apply, Pad.beside_right]; exact 𝒜.off _ m

theorem base (s : Spectator (ι.obj V)) (X : SumSubobject _ κ) : c (Pad.left s X) = t X := by
  obtain ⟨p, m⟩ := h; rw [Pad.chart_apply, p.beside_left s (p.spec_iff.1 s), 𝒜.base _ _ m]

end Frame

variable (𝒜) in
def Reg (V : S) : Class (lin (ι.obj V)) where
  Mem X := ∀ c, 𝒜.Frame (V := V) c → C.regular A (c (Pad.right t.spec X))
  top := by simp
  inf h k c f := by simpa using Class.inf _ (h c f) (k c f)
  map h c f := by simpa using Class.map _ (h c f)
  comap h c f := by simpa using Class.comap _ (h c f)

variable (𝒜) in
structure Sec (F : SumSubobject (ι.obj V) κ) (Y : ∀ k, SumSubobject (ι.obj (V ⊗ B)) (Fin k × κ)) : Prop where
  spec : Spectator (ι.obj V)
  strict (k) : strict ι _ (Y k)
  reads {c : Chart L (ι.obj (V ⊗ B))} : 𝒜.Frame c → Reads σ c (Pad.right t.spec F) Y

end Atlas
end GaussianFoundations.Cat.Frames
