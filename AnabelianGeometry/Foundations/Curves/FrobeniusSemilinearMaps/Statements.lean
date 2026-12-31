import Mathlib
import AnabelianGeometry.Foundations.Curves.FrobeniusSemilinearMaps.MainStatement

noncomputable section

namespace PadicSections
namespace G
namespace InverseFrobeniusLinearOrders

open Polynomial Classical

variable {k0 Kt : Type} [Field k0] [Field Kt] [Algebra k0 Kt] {y : Kt}

def LiesOverInfinity (C : IntermediateField (RationalBaseField₂ k0 y) Kt) (P : B.HPlace k0 C) : Prop :=
  ∀ yC ∈ ElementsEqualTo C y, 1 < P.1.valuation yC

def PlaceLiesOverPoint (C : IntermediateField (RationalBaseField₂ k0 y) Kt) (a : k0) (P : B.HPlace k0 C) : Prop :=
  ∀ t ∈ ElementsEqualTo C (y - algebraMap k0 Kt a), P.1.valuation t < 1

def LvS (C : IntermediateField (RationalBaseField₂ k0 y) Kt) (m : B.HPlace k0 C → ℤ) : Set Kt :=
  {x | ∃ c : C, (c : Kt) = x ∧ ∀ P, OrderAtLeast₃ P.1 c (m P)}

def KaP (p : ℕ) [NeZero p] (C : IntermediateField (RationalBaseField₂ k0 y) Kt) (Dp : PsiSemilinearData.Dat Kt p) (P : B.HPlace k0 C)
    (ka : ℤ) : Prop :=
  ∀ j : ℤ, PsiSemilinearData.psi Dp '' {x | ∃ c : C, (c : Kt) = x ∧ OrderAtLeast₃ P.1 c j} =
    {x | ∃ c : C, (c : Kt) = x ∧ OrderAtLeast₃ P.1 c ⌈((j + ka : ℤ) : ℚ) / p⌉}

def DeP (p : ℕ) [NeZero p] (k0 Kt : Type) [Field k0] [Field Kt] [Algebra k0 Kt] (y : Kt)
    (C : IntermediateField (RationalBaseField₂ k0 y) Kt) (Si Fs : Finset k0) (Dp : PsiSemilinearData.Dat Kt p) (de : B.HDiv k0 C) : Prop :=
  ∀ P : B.HPlace k0 C, (∀ yC ∈ ElementsEqualTo C y, P.1 ∉ KummerReductionSourceData.NonUnitPlacesOfTranslates k0 yC Fs → de P = 0) ∧ (∀ a ∈ Si, PlaceLiesOverPoint C a P → de P = 0) ∧
    (LiesOverInfinity C P → de P = 1) ∧ ∀ ka, KaP p C Dp P ka → (p - 1 : ℤ) * (de P - 1) ≤ ka ∧ ka < (p - 1 : ℤ) * de P

def DvP (k0 Kt : Type) [Field k0] [Field Kt] [Algebra k0 Kt] (y : Kt) (C : IntermediateField (RationalBaseField₂ k0 y) Kt)
    (n : ℕ) (w : Kt) (dv : B.HDiv k0 C) : Prop :=
  ∀ P : B.HPlace k0 C, ∀ fC ∈ ElementsEqualTo C (w ^ n), OrdEq P.1 fC (n * dv P)

def ShiftedRiemannRochSpace (C : IntermediateField (RationalBaseField₂ k0 y) Kt) (de : B.HDiv k0 C) (E : B.HPlace k0 C → ℤ) : Set Kt :=
  LvS C (fun P => de P - E P)

def NP : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (k0 Kt : Type) [Field k0] [Finite k0] [CharP k0 p] [Field Kt]
    [Algebra k0 Kt] (y : Kt) (C K1 : IntermediateField (RationalBaseField₂ k0 y) Kt) (n : ℕ) (w w' : Kt) (Si Fs : Finset k0)
    (ga : ℤ) (om : KummerReductionSourceData.TeichmullerMapData k0 p) (D : PsiSemilinearData.Dat Kt (Nat.card k0)) (Dp : PsiSemilinearData.Dat Kt p)
    (de dv : B.HDiv k0 C), FrobeniusDecompositionSetting p k0 Kt y C K1 n w w' Si Fs ga om D Dp → DeP p k0 Kt y C Si Fs Dp de → DvP k0 Kt y C n w dv → ∀ i : ℕ, B.LSp ((p ^ i : ℤ) • dv) = ⊥

def T0 {q : ℕ} [NeZero q] (D : PsiSemilinearData.Dat Kt q) (n : ℕ) (w c : Kt) : Kt :=
  PsiSemilinearData.psi D ((w ^ n) ^ ((q - 1) / n) * c)

end InverseFrobeniusLinearOrders
end G
end PadicSections
