import Mathlib
import AnabelianGeometry.Foundations.Statements.MarkedCurves.GenusZero

noncomputable section

open Pointwise

namespace PadicSections
namespace G
namespace GenusZeroNumberField

open B

variable {G : Type} [Group G]
variable {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
variable {E' : Type} [Group E'] [TopologicalSpace E'] [IsTopologicalGroup E']

def KernelMarkedClosure {n : ℕ} (F : Subgroup E) (c : Fin n → F) (i : Fin n) : Subgroup F :=
  (Subgroup.zpowers (c i)).topologicalClosure

def Keeps {n : ℕ} (π : E →* G) (c : Fin n → π.ker) : Prop :=
  ∀ (e : E) (i : Fin n), ∃ f : π.ker,
    (fun x : π.ker => e * (x : E) * e⁻¹) '' (KernelMarkedClosure π.ker c i : Set π.ker) =
      (fun x : π.ker => (f : E) * (x : E) * (f : E)⁻¹) '' (KernelMarkedClosure π.ker c i : Set π.ker)

def IsMarkedKernelTypeZero (l : ℕ) {n : ℕ} (F : Subgroup E') (c' : Fin n → F) : Prop :=
  ∃ (p : ℕ) (k : Type) (_ : Field k), p.Prime ∧ p ≠ l ∧ CharP k p ∧ IsAlgClosed k ∧
    (∀ x : k, ∃ m : ℕ, 1 ≤ m ∧ x ^ (p ^ m) = x) ∧
    ∃ a : Fin n → Option k, HR.PtNorm a ∧ ∃ al : HR.MarkedLineGaloisGroup l a ≃ₜ* F, HR.Mark F c' l a al

def IsMatchWithExponent {n : ℕ} (π : E →* G) (π' : E' →* G) (c : Fin n → π.ker) (c' : Fin n → π'.ker)
    (g : G) (be : π.ker ≃ₜ* π'.ker) (q : ℕ) : Prop :=
  ∃ (e : E) (e' : E'), π e = g ∧ π' e' = g ∧
    (∀ x y : π.ker, (y : E) = e * (x : E) * e⁻¹ → (be y : E') = e' * (be x : E') * e'⁻¹) ∧
    (∀ i, ∃ f : π'.ker, (KernelMarkedClosure π.ker c i).map be.toMulEquiv.toMonoidHom =
      MulAut.conj f • KernelMarkedClosure π'.ker c' i) ∧
    ∀ i : Fin n, i.1 = 0 →
      (∃ f : π'.ker, be (c i) = f * c' i * f⁻¹) ∧
      ∃ f : π'.ker, e' * (c' i : E') * e'⁻¹ = (f : E') * ((c' i : E') ^ q) * (f : E')⁻¹

def CentralisingLiftSet (π : E →* G) (π' : E' →* G) : Set G :=
  {g | ∃ (e : E) (e' : E'), π e = g ∧ π' e' = g ∧ (∀ x ∈ π.ker, e * x * e⁻¹ = x) ∧
    ∀ x ∈ π'.ker, e' * x * e'⁻¹ = x}

def Gen (π : E →* G) (π' : E' →* G) (DD : Set (G × (π.ker ≃ₜ* π'.ker) × ℕ)) [TopologicalSpace G]
    [IsTopologicalGroup G] : Prop :=
  (Subgroup.closure ((fun t => t.1) '' DD ∪ CentralisingLiftSet π π')).topologicalClosure = ⊤

variable {K : Type} [Field K]

def nrm (u : ValuationSubring (HE.Cl K)) : ℕ :=
  Nat.card (IsLocalRing.ResidueField (HE.below u))

def Hyp (l : ℕ) {n : ℕ} (π : E →* HE.GK K) (π' : E' →* HE.GK K) (c : Fin n → π.ker) (c' : Fin n → π'.ker)
    (S : Set (ValuationSubring K)) : Prop :=
  Continuous π ∧ Function.Surjective π ∧ Continuous π' ∧ Function.Surjective π' ∧
  Keeps π c ∧ Keeps π' c' ∧ IsMarkedKernelTypeZero l π'.ker c' ∧ S.Finite ∧
  ∀ u : ValuationSubring (HE.Cl K), u ≠ ⊤ → HE.below u ∉ S →
    ∃ (g : HE.GK K) (be : π.ker ≃ₜ* π'.ker), HE.FrobAt g u ∧ IsMatchWithExponent π π' c c' g be (nrm u)

end GenusZeroNumberField

end G
end PadicSections
