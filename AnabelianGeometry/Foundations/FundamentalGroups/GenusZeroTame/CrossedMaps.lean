import Mathlib
import AnabelianGeometry.Foundations.FundamentalGroups.GenusZeroTame.Statement

noncomputable section

namespace PadicSections
namespace G
namespace GenusZeroPrimeToP

def finiteCuspTriples (n : ℕ) : Set (Fin n × Fin n × Fin n) :=
  {x | x.1 ≠ x.2.1 ∧ x.2.1 ≠ x.2.2 ∧ x.1 ≠ x.2.2 ∧ x.1.1 ≠ 2 ∧ x.2.1.1 ≠ 2 ∧ x.2.2.1 ≠ 2}

def xOf {F : Type} [Field F] {n : ℕ} (b : Fin n → Option F) (x : Fin n × Fin n × Fin n) : F :=
  ((b x.2.1).getD 0 - (b x.1).getD 0) / ((b x.2.2).getD 0 - (b x.1).getD 0)

variable {K : Type} [Field K]

def CuspGeneratorClosure {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E] {n : ℕ}
    (π : E →* HE.GK K) (c : Fin n → π.ker) (m : Fin n) : Subgroup π.ker :=
  (Subgroup.zpowers (c m)).topologicalClosure

def NormalizesCuspSubgroup {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E] {n : ℕ}
    (π : E →* HE.GK K) (c : Fin n → π.ker) (m : Fin n) (e : E) : Prop :=
  ∀ f : π.ker, f ∈ CuspGeneratorClosure π c m ↔
    (⟨e * f.1 * e⁻¹, (MonoidHom.normal_ker π).conj_mem f.1 f.2 e⟩ : π.ker) ∈ CuspGeneratorClosure π c m

def FixesConstants₂ (p : ℕ) (g : HE.GK K) : Prop := ∀ z ∈ HE.kSet (K := K) p, g z = z

end GenusZeroPrimeToP
end G
end PadicSections
