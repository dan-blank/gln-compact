import Mathlib
import AnabelianGeometry.Foundations.Valuations.FiniteFibres.Statements

noncomputable section

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots

abbrev EllAdicAlgClosure (l : ℕ) [Fact l.Prime] : Type := PadicAlgCl l

def qw {C : Type} [Field C] (w : ValuationSubring (HE.Cl C)) : ℕ :=
  Nat.card (IsLocalRing.ResidueField (HE.below w))

def InPowMulIntegralClosure (l : ℕ) [Fact l.Prime] (k : ℕ) {E : Type} [Field E] [Algebra ℚ_[l] E] (x : E) : Prop :=
  ∃ f : Polynomial ℤ_[l], f.Monic ∧
    (f.map ((algebraMap ℚ_[l] E).comp PadicInt.Coe.ringHom)).eval (x / (l : E) ^ k) = 0

def OrdAt (l : ℕ) [Fact l.Prime] (v : Valuation (EllAdicAlgClosure l) NNReal) {C E : Type} [Field C] [Field E]
    [Algebra ℚ_[l] E] (j : E →ₐ[ℚ_[l]] EllAdicAlgClosure l) (W : HE.GK C →* Matrix.GeneralLinearGroup (Fin 2) E)
    (w : ValuationSubring (HE.Cl C)) : Prop :=
  ∀ g, HE.FrobAt g w → v (j (HE.tau W g) * (qw w : EllAdicAlgClosure l)) = 1

def TauEqFourOnGeometricPart (p : ℕ) {C E : Type} [Field C] [Field E]
    (W : HE.GK C →* Matrix.GeneralLinearGroup (Fin 2) E) : Prop :=
  ∀ g ∈ HE.barPart (K := C) p ⊤, HE.tau W g = 4

def IsUnramifiedOneModCube (l : ℕ) [Fact l.Prime] {C E : Type} [Field C] [Field E] [Algebra ℚ_[l] E]
    [TopologicalSpace E] (W : HE.GK C →* Matrix.GeneralLinearGroup (Fin 2) E) : Prop :=
  HE.Unram W ∧
    ∀ g i j, InPowMulIntegralClosure l 3 ((W g : Matrix (Fin 2) (Fin 2) E) i j - (1 : Matrix (Fin 2) (Fin 2) E) i j)

def OrdinaryIffOfPowEq : Prop :=
  ∀ (l : ℕ) [Fact l.Prime] (v : Valuation (EllAdicAlgClosure l) NNReal) (E : Type) [Field E] [Algebra ℚ_[l] E]
    (j : E →ₐ[ℚ_[l]] EllAdicAlgClosure l) (x y : Matrix.GeneralLinearGroup (Fin 2) E) (qx qy a b : ℕ),
    1 ≤ a → 1 ≤ b → x ^ a = y ^ b → qx ^ a = qy ^ b → v (qx : EllAdicAlgClosure l) < 1 →
    (v (j (TraceSqDivDet x) * (qx : EllAdicAlgClosure l)) = 1 ↔ v (j (TraceSqDivDet y) * (qy : EllAdicAlgClosure l)) = 1)

def V0 : Prop :=
  ∀ (l p : ℕ) [Fact l.Prime], p.Prime → ∃ v : Valuation (EllAdicAlgClosure l) NNReal, v (p : EllAdicAlgClosure l) < 1

end FunctionFieldLFunctionRoots
end G
end PadicSections
