import GaussianModel.QuaternionForms.Length.GaugeConstruction

noncomputable section
namespace Arakelov
open scoped ENNReal
variable {α β : Type} [Lattice α] [OrderBot α] [Lattice β] [OrderBot β]

variable (α) in
structure Height where
  Coherent : α → Prop
  toFun : α → ℝ
  bot : Coherent ⊥
  sup {X Y} : Coherent X → Coherent Y → Coherent (X ⊔ Y)
  inf {X Y} : Coherent X → Coherent Y → Coherent (X ⊓ Y)
  nonneg {X} : Coherent X → 0 ≤ toFun X
  submodular {X Y} : Coherent X → Coherent Y → toFun (X ⊓ Y) + toFun (X ⊔ Y) ≤ toFun X + toFun Y

namespace Height
instance : CoeFun (Height α) fun _ => α → ℝ := ⟨toFun⟩

section
variable (η : Height α) (U' U X : α)

structure Part : Prop where
  coherent : η.Coherent X
  le : X ≤ U

def least : ℝ := ⨅ Y : {Y // η.Part U Y ∧ X ≤ Y}, η Y

def h0 : ℝ≥0∞ := ⨆ (X) (_ : η.Part U' X), .ofReal (η.least U' X - η.least U X)

def h1 : ℝ≥0∞ := ⨆ (X) (_ : η.Part U X), ⨅ (Y) (_ : η.Part U' Y), .ofReal (η.least U (X ⊔ Y) - η.least U Y)

def mass : ℝ≥0∞ := η.h0 U' U + η.h1 U' U

def deg : ℝ := (η.h0 U' U).toReal - (η.h1 U' U).toReal
end

variable {η η' : Height α} {θ : Height β} {U U' U'' X X' Y Y' : α} {V V' Z : β} {c ε : ℝ} {f : α → β} {g : β → α}

theorem Part.bot : η.Part U ⊥ := ⟨η.bot, bot_le⟩
theorem Part.sup (h : η.Part U X) (k : η.Part U Y) : η.Part U (X ⊔ Y) := ⟨η.sup h.1 k.1, sup_le h.2 k.2⟩
theorem Part.inf (h : η.Part U X) (k : η.Coherent Y) : η.Part U (X ⊓ Y) := ⟨η.inf h.1 k, inf_le_of_left_le h.2⟩
theorem Part.mono (h : η.Part U' X) (l : U' ≤ U) : η.Part U X := ⟨h.1, h.2.trans l⟩

theorem Part.least_le (h : η.Part U Y) (l : X ≤ Y) : η.least U X ≤ η Y :=
  ciInf_le (f := fun Y : {Y // η.Part U Y ∧ X ≤ Y} => η Y) ⟨0, Set.forall_mem_range.2 fun Y => η.nonneg Y.2.1.1⟩ ⟨Y, h, l⟩

theorem Part.le_least (h : η.Part U X) (k : ∀ Y, η.Part U Y → X ≤ Y → c ≤ η Y) : c ≤ η.least U X :=
  have : Nonempty {Y // η.Part U Y ∧ X ≤ Y} := ⟨X, h, le_rfl⟩
  le_ciInf fun Y => k _ Y.2.1 Y.2.2

theorem Part.least_mono (h : η.Part U' Y) (l : X ≤ Y) (u : U' ≤ U) : η.least U X ≤ η.least U' Y :=
  h.le_least fun _ k m => (k.mono u).least_le (l.trans m)

theorem Part.le_h0 (h : η.Part U' X) : .ofReal (η.least U' X - η.least U X) ≤ η.h0 U' U := le_iSup₂_of_le X h le_rfl

variable (η θ f g) in
structure IsMap : Prop where
  gc : GaloisConnection f g
  map {X : α} : η.Coherent X → θ.Coherent (f X)
  comap {X : α} {Z : β} : η.Coherent X → θ.Coherent Z → η.Coherent (X ⊓ g Z)
  fibre {X : α} {Z : β} : η.Coherent X → θ.Coherent Z → η (X ⊓ g Z) + θ (f X ⊔ Z) ≤ η X + θ Z

theorem isMap_id (η : Height α) : IsMap η η id id := ⟨.id, id, η.inf, η.submodular⟩

theorem IsMap.least_le (m : IsMap η θ f g) (x : η.Part U X) (z : θ.Part V' Z) {A B} (a : A ≤ X) (a' : f A ≤ Z) (b : B ≤ f X ⊔ Z)
    (u : U ⊓ g V' ≤ U') (v : f U ⊔ V' ≤ V) : η.least U' A + θ.least V B ≤ η.least U X + θ.least V' Z := by
  refine sub_le_iff_le_add.1 (x.le_least fun P p l => sub_le_comm.1 (z.le_least fun Q q k => ?_))
  have s := Part.least_le (U := U') ⟨m.comap p.1 q.1, (inf_le_inf p.2 (m.gc.monotone_u q.2)).trans u⟩ (le_inf (a.trans l) (m.gc.le_u (a'.trans k)))
  have t := Part.least_le (U := V) ⟨θ.sup (m.map p.1) q.1, (sup_le_sup (m.gc.monotone_l p.2) q.2).trans v⟩ (b.trans (sup_le_sup (m.gc.monotone_l l) k))
  linarith [m.fibre p.1 q.1]

theorem Part.gap_mono (x : η.Part U' X) (y : η.Part U' Y) (l : X ≤ Y) (u : U' ≤ U) : η.least U' X - η.least U X ≤ η.least U' Y - η.least U Y := by
  linarith [η.isMap_id.least_le (x.mono u) y le_rfl l le_sup_right inf_le_right (sup_le le_rfl u) (U' := U') (V := U)]

theorem Part.step_anti (x : η.Part U' (X ⊔ Y)) (y : η.Part U Y') (l : Y ≤ Y') (u : U' ≤ U) :
    η.least U (X ⊔ Y') - η.least U Y' ≤ η.least U' (X ⊔ Y) - η.least U' Y := by
  linarith [η.isMap_id.least_le (B := X ⊔ Y') x y le_sup_right l (sup_le_sup_right le_sup_left _) inf_le_left (sup_le u le_rfl)]

@[simp] theorem h0_self : η.h0 U U = 0 := by simp [h0]
@[simp] theorem h1_self : η.h1 U U = 0 := le_zero_iff.1 (iSup₂_le fun X x => iInf₂_le_of_le X x (by simp))
@[simp] theorem mass_self : η.mass U U = 0 := by simp [mass]

structure Matches (η : Height α) (θ : Height β) (f : α → β) (U : α) (V : β) : Prop where
  part {X : α} : η.Part U X → θ.Part V (f X) ∧ θ (f X) ≤ η X
  mono {X Y : α} : η.Coherent X → η.Coherent Y → X ≤ Y → f X ≤ f Y
  cofinal {Z : β} : θ.Part V Z → ∃ X, η.Part U X ∧ Z ≤ f X
  lift {X Y : α} {Z : β} : η.Part U X → η.Part U Y → θ.Part V Z → f X ≤ Z → f Y ≤ Z → ∃ A, η.Part U A ∧ X ⊔ Y ≤ A ∧ η A ≤ θ Z

theorem Matches.least_sup (m : Matches η θ f U V) (x : η.Part U X) (y : η.Part U Y) : θ.least V (f X ⊔ f Y) = η.least U (X ⊔ Y) :=
  le_antisymm ((x.sup y).le_least fun _ a l =>
      ((m.part a).1.least_le (sup_le (m.mono x.1 a.1 (le_sup_left.trans l)) (m.mono y.1 a.1 (le_sup_right.trans l)))).trans (m.part a).2)
    (((m.part x).1.sup (m.part y).1).le_least fun _ z l =>
      have ⟨_, a, k, e⟩ := m.lift x y z (le_sup_left.trans l) (le_sup_right.trans l); (a.least_le k).trans e)

theorem Matches.least (m : Matches η θ f U V) (x : η.Part U X) : θ.least V (f X) = η.least U X := by simpa using m.least_sup x x

theorem Matches.h0 (m' : Matches η θ f U' V') (m : Matches η θ f U V) (u : U' ≤ U) (v : V' ≤ V) : θ.h0 V' V = η.h0 U' U := by
  refine le_antisymm (iSup₂_le fun Z z => ?_) (iSup₂_le fun X x => m'.least x ▸ m.least (x.mono u) ▸ (m'.part x).1.le_h0)
  obtain ⟨X, x, l⟩ := m'.cofinal z
  grw [z.gap_mono (m'.part x).1 l v, m'.least x, m.least (x.mono u), x.le_h0]

theorem Matches.h1 (m' : Matches η θ f U' V') (m : Matches η θ f U V) (u : U' ≤ U) (v : V' ≤ V) : θ.h1 V' V = η.h1 U' U := by
  refine le_antisymm (iSup₂_le fun Z z => ?_) (iSup₂_le fun X x => le_iSup₂_of_le _ (m.part x).1 (le_iInf₂ fun Z z => ?_))
  · obtain ⟨X, x, l⟩ := m.cofinal z
    refine le_iSup₂_of_le X x (le_iInf₂ fun Y y => iInf₂_le_of_le _ (m'.part y).1 ?_)
    rw [← m.least_sup x (y.mono u), m.least (y.mono u)]; gcongr
    exact ((m.part x).1.sup (m.part (y.mono u)).1).least_mono (sup_le_sup_right l _) le_rfl
  · obtain ⟨Y, y, l⟩ := m'.cofinal z
    refine iInf₂_le_of_le Y y (ENNReal.ofReal_le_ofReal ?_)
    rw [← m.least_sup x (y.mono u), ← m.least (y.mono u)]
    exact ((m.part x).1.sup (z.mono v)).step_anti (m.part (y.mono u)).1 l le_rfl

theorem Matches.mass (m' : Matches η θ f U' V') (m : Matches η θ f U V) (u : U' ≤ U) (v : V' ≤ V) : θ.mass V' V = η.mass U' U :=
  congr($(m'.h0 m u v) + $(m'.h1 m u v))

structure IsTwist (η η' : Height α) (U' U : α) (c : ℝ) : Prop where
  coherent : η'.Coherent = η.Coherent
  mono {X Y : α} : η.Coherent X → η.Coherent Y → X ≤ Y → η' X - η X ≤ η' Y - η Y
  near {Y : α} : η.Part U Y → ∃ X, η.Part U' X ∧ X ≤ Y ∧ η' Y - η Y ≤ η' X - η X + c

theorem IsTwist.part (t : IsTwist η η' U' U c) : η'.Part Y X ↔ η.Part Y X := ⟨fun h => ⟨t.1 ▸ h.1, h.2⟩, fun h => ⟨t.1 ▸ h.1, h.2⟩⟩

end Height
end Arakelov
