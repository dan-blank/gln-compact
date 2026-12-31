import AnabelianGeometry.Foundations.Curves.FrobeniusSlopes.LeastOrder

noncomputable section
open scoped Classical
namespace PadicSections
namespace G
namespace FrobeniusSlopes
open PowerSeries

structure FunctionsWithPolesData (O K A Z B : Type) [CommRing O] [Field K] [CommRing A] [Algebra O A] [CommRing B] [Algebra O B] where
  (N : ℕ) (ι : A →ₐ[O] B) (F : B →ₐ[O] B) (ev : Z → (B →ₗ[O] O)) (rg : Z → Subalgebra O B) (lv : B → ℕ → Prop) (ps : Z → B) (al be : Z → K) (Q : Polynomial K)
namespace FunctionsWithPolesData
variable {O K A Z B : Type} [CommRing O] [Field K] [Algebra O K] [CommRing A] [Algebra O A] [CommRing B] [Algebra O B] (D : FrobeniusSlopeData O K A Z) (E : FunctionsWithPolesData O K A Z B)
def tau (n : ℕ) (T : Set Z) (L : ℕ) (h : B) : K := ∑ᶠ (z : Z) (_ : z ∉ T ∧ 0 < L ∧ D.pe z ∣ n * L), (E.al z ^ (n * L / D.pe z) + E.be z ^ (n * L / D.pe z)) * algebraMap O K (E.ev z h)
def PoleTraceSeries (n : ℕ) (T : Set Z) (h : B) : PowerSeries K := PowerSeries.mk fun L => tau D E n T L h
def Bd (n : ℕ) (T : Set Z) (P : PowerSeries K) (d c : ℕ) : Prop := ∀ h (k L : ℕ), (∀ z ∉ T, h ∈ E.rg z) → E.lv h k →
  HasOrderAtLeast₃ D.π (E.N / 4 * (9 / 10 * (n * L) - k - d) - E.N / 10 ^ 6 * (n * L) - c) (coeff L (P * PoleTraceSeries D E n T h))
def Fn : Prop := 1 ≤ E.N ∧ (∀ h, E.F (E.ι h) = E.ι (D.F h)) ∧ (∀ z h, E.ι h ∈ E.rg z ∧ E.ev z (E.ι h) = D.ev z h) ∧ (∀ z, ∀ h ∈ E.rg z, ∀ h' ∈ E.rg z, E.ev z (h * h') = E.ev z h * E.ev z h') ∧
  (∀ z, ∀ h ∈ E.rg (D.fr z), E.F h ∈ E.rg z ∧ E.ev z (E.F h) = E.ev (D.fr z) h) ∧ (∀ h, ∃ k, E.lv h k) ∧ (∀ h k, E.lv h k → E.lv h (k + 1) ∧ E.lv (E.F h) (k + 1)) ∧
  (∀ h h' k, E.lv h k → E.lv h' k → E.lv (h * h') (k + D.C)) ∧ (∀ (c d k : ℕ) h, d + c ≤ D.q ^ k → D.HasLinearDegreeGrowth c d h → E.lv (E.ι h) (k + D.C)) ∧
  ∀ z, E.lv (E.ps z) D.C ∧ (∀ z' ≠ z, E.ps z ∈ E.rg z') ∧ E.ι (D.t - algebraMap O A (D.ev z D.t)) * E.ps z = E.ι (∑ x, D.ev z (D.eb x) • D.ea x)
end FunctionsWithPolesData
end FrobeniusSlopes
end G
end PadicSections
