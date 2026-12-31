import GaussianModel.Arakelov.Motives.Sheaves.FiniteHeightSubspaces
import GaussianModel.Arakelov.Motives.Sheaves.ProductSections
import GaussianModel.Arakelov.Digits.AdmissibleNumbers
import GaussianModel.Arakelov.Lattices.Main
import GaussianModel.Arakelov.MatrixModules.LegsAndSites
import GaussianModel.Arakelov.MatrixModules.SegreRegularity
import GaussianModel.Arakelov.MatrixModules.KoszulExactness

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Arakelov.Motive
open GaussianVarieties Ground GaussianFoundations.Laurent Matrix Function Filter RamanujanBound
open GaussianVarieties.Jets (Idx)
open GaussianFoundations (Site)
open RankTwoForms.Planes (Adm)

section
variable {Λ : Type} [Countable Λ] {l : Λ ↪ Site} {S : Set Site} {γ : Type*} [MulAction Sym γ] {z : γ}

theorem lies_legs : Lies S l ↔ ∀ j, l j ∈ S := by
  simp only [← lies_site, ← lies_pi]; exact ⟨(·.of fun _ e => congr(⇑$e)), (·.of fun _ e => DFunLike.coe_injective e)⟩

instance instNominalEmbeddingSite : Nominal (Λ ↪ Site) := ⟨fun _ => lies_legs.2 fun _ => trivial⟩

theorem legs_apart : l ⫫ z ↔ Lies (Set.range l)ᶜ z :=
  ⟨fun ⟨_, a, b⟩ => b.mono (Set.compl_subset_compl.2 (Set.range_subset_iff.2 (lies_legs.1 a))), fun h => ⟨_, lies_legs.2 Set.mem_range_self, h⟩⟩

theorem legs_ne {Λ' : Type} [Countable Λ'] {l' : Λ' ↪ Site} (h : l ⫫ l') (j j') : l j ≠ l' j' := fun e => lies_legs.1 (legs_apart.1 h) j' ⟨j, e⟩

end

variable [Ground]

structure Based where
  X : Variety Qbar
  [projective : X.Projective]
  G : Type
  [group : AddCommGroup G]
  [countable : Countable G]
  D : Degrees τ G X.G
  {d r : ℕ}
  frame : Digit.Frame X d
  Λ : Idx
  place (a) : Place Λ fun i => frame.V (D.val a i)
  axes : (Digit.forms X D).Axes r

attribute [instance] Based.projective Based.group Based.countable

namespace Based
variable (𝓧 𝓨 : Based)

abbrev C := Digit.forms 𝓧.X 𝓧.D
abbrev κ (a) := (𝓧.place a).κ
abbrev forms (a) (S : Set Site := .univ) := Legs.sized (𝓧.C.deg a) S
abbrev unit := 𝓧.axes.unit

variable {𝓧 𝓨} in
theorem box_mem {a b x y} (h : 𝓧.C.deg a x) (k : 𝓨.C.deg b y) :
    (Digit.forms (𝓧.X.prod 𝓨.X) (𝓧.D.prod 𝓨.D)).deg (a, b) fun i => (𝓧.X.snd 𝓨.X).ring (y i) * (𝓧.X.fst 𝓨.X).ring (x i) :=
  ⟨RingClosed.mul (k.1.map _) (h.1.map _), (h.2.and k.2).mono fun _ h =>
    (𝓧.X.prod 𝓨.X).mul_mem ((𝓧.X.snd 𝓨.X).map_mem h.2) ((𝓧.X.fst 𝓨.X).map_mem h.1) (Prod.ext (zero_add _) (add_zero _))⟩

abbrev prod : Based where
  X := 𝓧.X.prod 𝓨.X
  G := 𝓧.G × 𝓨.G
  D := 𝓧.D.prod 𝓨.D
  frame := frameProd 𝓧.frame 𝓨.frame
  Λ := .of (𝓧.Λ ⊕ 𝓨.Λ)
  place a := (𝓧.place a.1).prod (𝓨.place a.2)
  axes := ⟨𝓧.axes.cone.prod 𝓨.axes.cone, (𝓧.unit, 𝓨.unit), ⟨𝓧.axes.unit_mem, 𝓨.axes.unit_mem⟩, _, fun j =>
    box_mem (𝓧.axes.mem (Graded.Axes.pairs j).1) (𝓨.axes.mem (Graded.Axes.pairs j).2)⟩

end Based

variable [Plain]

theorem admissibleSiteAction_tame {x} (h : x ∈ Legs.sized Adm) : admissibleSiteAction.op x ∈ Arakelov.Lattice.tame := by
  obtain ⟨_, 𝔉, a, k, p⟩ := exists_frame_admissibleSiteAction_op_eq_rows h
  obtain ⟨_, -, y, q, -⟩ := Arakelov.Lattice.exists_within 𝔉 k
  exact Set.mem_of_eq_of_mem (p.trans q.symm) y.2

def legs : Action Tame (Adm (τ := τ)) := admissibleSiteAction.hom.codRestrict Arakelov.Lattice.tame fun x => admissibleSiteAction.op_eq x.2 ▸ admissibleSiteAction_tame x.2

@[simp] theorem val_legs (x) : Tame.val (legs.op x) = admissibleSiteAction.op x := by unfold Action.op; split_ifs <;> rfl

attribute [irreducible] legs

namespace Based
variable (𝓧 : Based) {l : 𝓧.Λ ↪ Site} {a b c : 𝓧.G} {x y : Legs τ 𝓧.X.A} {S T : Set Site}

def act (l : 𝓧.Λ ↪ Site) (a b : 𝓧.G) (x : Legs τ 𝓧.X.A) : Matrix (𝓧.κ a) (𝓧.κ b) Tame :=
  (Place.expand l _ _ (fun _ => 𝓧.frame.mat _ _) x).map legs.op

variable {𝓧}

end Based

structure Port (𝓧 : Based) (I : 𝓧.G → Type) where
  {ι : Idx}
  legs : 𝓧.Λ ↪ Site
  deg : 𝓧.G → 𝓧.G
  deg_sub (a b) : deg b - deg a = b - a
  index (a) : I a ≃ ι × 𝓧.κ (deg a)

namespace Port
variable {𝓧 𝓨 : Based} {I : 𝓧.G → Type} {J : 𝓨.G → Type} (P : Port 𝓧 I) (Q : Port 𝓨 J) {a b c e : 𝓧.G} {x y : Legs τ 𝓧.X.A} {S T : Set Site}

def mat (a b : 𝓧.G) (x : Legs τ 𝓧.X.A) : Matrix (I a) (I b) Tame := .of fun i j =>
  if (P.index a i).1 = (P.index b j).1 then 𝓧.act P.legs _ _ x (P.index a i).2 (P.index b j).2 else 0

@[simp] theorem mat_zero : P.mat a b 0 = 0 := by ext : 1; simp [mat, Based.act]

def prod (h : P.legs ⫫ Q.legs) : Port (𝓧.prod 𝓨) fun a => I a.1 × J a.2 where
  ι := .of (P.ι × Q.ι)
  legs := ⟨_, P.legs.injective.sumElim Q.legs.injective (legs_ne h)⟩
  deg a := (P.deg a.1, Q.deg a.2)
  deg_sub _ _ := Prod.ext (P.deg_sub ..) (Q.deg_sub ..)
  index _ := ((P.index _).prodCongr (Q.index _)).trans (.prodProdProdComm ..)

variable {P Q} (h : P.legs ⫫ Q.legs) {a b : 𝓧.G × 𝓨.G} {x : Legs τ (𝓧.X.prod 𝓨.X).A}

end Port

attribute [irreducible] Based.act Port.mat

end Arakelov.Motive
