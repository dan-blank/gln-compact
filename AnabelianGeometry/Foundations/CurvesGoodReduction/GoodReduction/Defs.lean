import Mathlib
import AnabelianGeometry.Foundations.FinitenessOfRationalPoints.DivisorClasses.DegreeZeroClasses
import AnabelianGeometry.Foundations.Ordinarity.OrdinaryCover.FormsCartierOperator

noncomputable section

universe u

namespace PadicSections
namespace V

open B

structure GoodRed (E : Type u) [Field E] (O : ValuationSubring E) (F : Type u) [Field F]
    [Algebra E F] (Fb : Type u) [Field Fb] [Algebra (IsLocalRing.ResidueField O) Fb] where
  A : ValuationSubring F
  int_iff : ∀ c : E, algebraMap E F c ∈ A ↔ c ∈ O
  val_surj : ∀ a : F, ∃ c : E, A.valuation a = A.valuation (algebraMap E F c)
  res : A →+* Fb
  res_surj : Function.Surjective res
  res_eq_zero : ∀ a : A, res a = 0 ↔ A.valuation (a : F) < 1
  res_const : ∀ (c : E) (hc : c ∈ O), res ⟨algebraMap E F c, (int_iff c).2 hc⟩ =
    algebraMap (IsLocalRing.ResidueField O) Fb (IsLocalRing.residue O ⟨c, hc⟩)
  genus : ℤ
  fun_F : IsFunField E F
  isFunField_reduction : IsFunField (IsLocalRing.ResidueField O) Fb
  genus_F : IsGenus E F genus
  isGenus_reduction : IsGenus (IsLocalRing.ResidueField O) Fb genus

variable {E : Type u} [Field E] {O : ValuationSubring E} {F : Type u} [Field F] [Algebra E F]
  {Fb : Type u} [Field Fb] [Algebra (IsLocalRing.ResidueField O) Fb]

open Classical in
def GoodRed.red (G : GoodRed E O F Fb) (f : F) : Fb :=
  if h : f ∈ G.A then G.res ⟨f, h⟩ else 0

theorem Defs_red_mem (G : GoodRed E O F Fb) {f : F} (hf : f ∈ G.A) :
    G.red f = G.res ⟨f, hf⟩ := by
  unfold GoodRed.red
  rw [dif_pos hf]

def PtInt (O : ValuationSubring E) (V : HPlace E F) (f : F) : Prop :=
  f ∈ V.1 ∧ ∃ p : Polynomial O, p.Monic ∧
    V.1.valuation (p.eval₂ ((algebraMap E F).comp (algebraMap O E)) f) < 1

def GoodRed.RedOf (G : GoodRed E O F Fb) (V : HPlace E F)
    (W : HPlace (IsLocalRing.ResidueField O) Fb) : Prop :=
  ∀ f : F, f ∈ G.A → PtInt O V f → G.red f ∈ W.1

def GoodRed.DegreeOnePlaceUniqueReduction (G : GoodRed E O F Fb) : Prop :=
  ∀ V : HPlace E F, V.deg = 1 →
    (∃ W : HPlace (IsLocalRing.ResidueField O) Fb, G.RedOf V W ∧ W.deg = 1) ∧
      ∀ W W' : HPlace (IsLocalRing.ResidueField O) Fb, G.RedOf V W → G.RedOf V W' → W = W'

def GoodRed.redPt (G : GoodRed E O F Fb) (h : G.DegreeOnePlaceUniqueReduction) (V : HPlace E F) (hV : V.deg = 1) :
    HPlace (IsLocalRing.ResidueField O) Fb :=
  (h V hV).1.choose

variable (E F) in
def AllDegOne : Prop := ∀ V : HPlace E F, V.deg = 1

def GoodRed.FormRedTo (G : GoodRed E O F Fb) (ω : KaehlerDifferential E F)
    (ωb : KaehlerDifferential (IsLocalRing.ResidueField O) Fb) : Prop :=
  ∃ h t' : F, h ∈ G.A ∧ t' ∈ G.A ∧
    KaehlerDifferential.D (IsLocalRing.ResidueField O) Fb (G.red t') ≠ 0 ∧
    ω = h • KaehlerDifferential.D E F t' ∧
    ωb = G.red h • KaehlerDifferential.D (IsLocalRing.ResidueField O) Fb (G.red t')

def GoodRed.IsIntForm (G : GoodRed E O F Fb) (ω : KaehlerDifferential E F) : Prop :=
  ∃ ωb, G.FormRedTo ω ωb
