import GaussianModel.Foundations.Moduli.PrimeMultiplicityOne.Defs
import GaussianModel.Foundations.Moduli.PrimeMultiplicityOne.SubquotientLimit

noncomputable section
namespace GaussianFoundations.Moduli.Once
open Lin.Sub Filter Topology Galois Equiv Sheaf Places MeasureTheory GaussianFoundations.Fibres
variable {L : Lin} [World L] [Sheaves L] [Places L] (c : SmoothCurve L) (v : L.Place) (J : L.Place → ℝ) (φ : Flow.line → ℝ)
  {ι : Type} [Finite ι] {A B : L.Sub ι}

abbrev van (k : ℕ) : (Fib v).Sub (Fin k) := val v (c.σ.van k J)

def part (k : ℕ) : (Fib v).Sub (Fin k) := val v (c.K k φ) ⊔ van c v J k

abbrev sections (B : L.Sub ι) (k : ℕ) : (Fib v).Sub (Fin k × ι) := val v (c.σ.Γ k (sheaf B))

def Spans (A B : L.Sub ι) : Prop := ∀ g : Perm Site, Disjoint (g '' c.σ.sites) c.σ.sites → Nearly (fun k => (part c v J φ k).left ι) fun k =>
  sections c v (perm g A) k ⊓ (part c v J φ k).left ι ⊔ (val v (perm g B)).right _ ⊔ (van c v J k).left ι

variable {c J} (r : c.Regular J)
include r

variable (c J) in
structure IsEigenvalue {Ω : Lin} [Tensor Ω] (j : SitedFieldEmbedding (Fib v) Ω) (y : c.Valued Ω) : Prop where
  const ⦃ι : Type⦄ [Finite ι] (C : L.Sub ι) : c.C C → j (val v C) = y C
  le {ι : Type} [Finite ι] {A B : L.Sub ι} : c.Alg A → Bdl A → c.Alg B → Bdl B → lenMod J (sheaf B ⊔ sheaf A) ≤ lenMod J (sheaf B) → y A ≤ y B
  inf {ι : Type} [Finite ι] {A B : L.Sub ι} : c.Alg A → Bdl A → c.Alg B → Bdl B →
    (∀ᵐ v, J v ≠ 0 → val v (A ⊔ B) = val v A ⊔ val v B) → y (A ⊓ B) = y A ⊓ y B
  spans {ι : Type} [Finite ι] {A B : L.Sub ι} : c.Alg A → Bdl A → On c.σ.sites A → On c.σ.sites B → rk A + rk B = Nat.card ι →
    Spans c v J φ A B → y A ⊔ j (val v B) = ⊤

end GaussianFoundations.Moduli.Once
