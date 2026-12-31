import ArtinConjecture.GaloisFields.PadicHodgeTheory.FrobeniusAnnulus.SeriesBounds
set_option autoImplicit false
open ArtinSoluble.P PadicHodge Filter Topology ArtinGalois.FrobeniusAnnulusCircle
namespace ArtinGalois.CyclotomicTiltDescent
noncomputable section
variable {p : ℕ} [Fact p.Prime]

def rX (p : ℕ) (n : ℤ) : ℕ := ((-n) % (p : ℤ)).toNat

def ScaledCoefficientMem (z : Fl p) (n : ℤ) (v : Fl p) : Prop := InV z (v * varpi z ^ rX p n)

def XV' (z : Fl p) (n : ℤ) (v : Fl p) : Prop := MemFractionalPowerSpan z (v * varpi z ^ rX p n)

def IsScaledCoefficientSeries (z : Fl p) (F : ℤ → Fl p) : Prop := IsFixedFieldSeries z F ∧ ∀ n, ScaledCoefficientMem z n (F n)

def IsFractionalCoefficientSeries (z : Fl p) (F : ℤ → Fl p) : Prop := IsFixedFieldSeries z F ∧ ∀ n, XV' z n (F n)

def VarpiPowDvdCoeff (z : Fl p) (k : ℕ) (F : ℤ → Fl p) : Prop := ∀ n, varpi z ^ k ∣ F n

def GammaSubOneOrderStep : Prop := ∀ z : Fl p, IsZeta z → 7 ≤ p → ∀ (γ : Γ p) (m : ℕ), 2 ≤ m → EpsNear m γ → ¬ EpsNear (m + 1) γ →
  (∀ (G : ℤ → Fl p) (k : ℕ), IsScaledCoefficientSeries z G → VarpiPowDvdCoeff z k G → VarpiPowDvdCoeff z (k + p ^ m + 3) (completedCircleAction z γ G - G)) ∧
  (∀ H, IsFractionalCoefficientSeries z H → ∃ G, IsFractionalCoefficientSeries z G ∧ ∀ k : ℕ, VarpiPowDvdCoeff z (k + 2 * p ^ (m - 1) + 2) H →
      VarpiPowDvdCoeff z k G ∧ VarpiPowDvdCoeff z (k + 2 * p ^ (m - 1) + p ^ m - 1) (completedCircleAction z γ G - G - H)) ∧
  (∀ (G : ℤ → Fl p) (k : ℕ), IsFractionalCoefficientSeries z G → VarpiPowDvdCoeff z (k + 2 * p ^ (m - 1) + 2) (completedCircleAction z γ G - G) → VarpiPowDvdCoeff z k G) ∧
  (∀ (FV FV' : ℤ → Fl p) (k : ℕ), IsScaledCoefficientSeries z FV → IsFractionalCoefficientSeries z FV' → VarpiPowDvdCoeff z (k + 2) (FV + FV') → VarpiPowDvdCoeff z k FV ∧ VarpiPowDvdCoeff z k FV')

def Step178 : Prop := (∀ (q : ℕ) [Fact q.Prime], @GammaSubOneOrderAndInverse q _ ∧ @AxSenTateSplitDivisibility q _ ∧ @Stab178 q _) →
  ∀ (q : ℕ) [Fact q.Prime], @GammaSubOneOrderStep q _

end
end ArtinGalois.CyclotomicTiltDescent
