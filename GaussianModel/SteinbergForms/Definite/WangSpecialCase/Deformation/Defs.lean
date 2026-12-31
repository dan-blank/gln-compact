import GaussianModel.SteinbergForms.Model.MixedCMPoints

noncomputable section

namespace SteinbergForms.Definite.Wang
open GaussianFoundations GaussianFoundations.Motives Maass RankTwoForms SteinbergRankThree.Half Theta CM SteinbergForms.Deform
open SteinbergRankThree (AdicField)

variable [Datum] {σ : Scale} (K : Lin) [Tensor K] [ValuedField K] [AdicField σ K] (num : Qbar →+* Cl)

def HasTurns (z : Hs₂) (t : (Full D)ˣ) : Prop := ∀ (α : Type) [Fintype α] (site : α → D), (∃ k, ∀ a, addrLevel ^ k • site a ∈ lattice 1) → ∀ R > (0 : ℝ),
  ∃ c, ∀ h, Model.Plain h → modulus h = 1 → ∃ B : Bounds, B.C ≤ c ∧ ∀ w ∈ Set.Icc R⁻¹ R, ∀ ν : α → ℝ, (∀ a, |ν a| ≤ R) → ∀ r : Width, r.Pos → r 0 ≤ r 1 →
    ∃ X : Deformation (Option α) K 6 B r, (∀ g u : G, G.toGc u ∈ realFactor.rotations → X.fibre (g * u) = X.fibre g) ∧
      ∀ g ∈ CM.units, g ∈ fits {column} → (∃ a : F, reducedNorm₂ g.1 = algebraMap F FullAdeleRing a) → ∀ (d : D'ˣ) (g' : G), unitAddr d * g'.1 = Full.toAddr g →
        (X.fibre g' (unitMat d)⁻¹ z).Computes ((Model.special K num (t * g) h r w).comap fun a => (site a, ν a))

end SteinbergForms.Definite.Wang
