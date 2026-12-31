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

@[simp] theorem h0_self : η.h0 U U = 0 := by simp [h0]
@[simp] theorem h1_self : η.h1 U U = 0 := le_zero_iff.1 (iSup₂_le fun X x => iInf₂_le_of_le X x (by simp))
@[simp] theorem mass_self : η.mass U U = 0 := by simp [mass]

end Height
end Arakelov
