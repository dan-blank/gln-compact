import GaussianModel.Varieties.Pascal.Main

noncomputable section
namespace Arakelov.Places
open GaussianFoundations GaussianFoundations.Places Filter Topology GaussianVarieties GaussianVarieties.Pascal Setting Ground

def Conj {L : Lin} [World L] {α : Type} (ε h : ℝ) (X Y : α → L.Sub Unit) : Prop :=
  ∃ u : L.Map Unit Unit, Function.Bijective u ∧ Bdl u.graph ∧ ht u.graph ≤ h ∧ ∀ a, dist (u.image (X a)) (Y a) ≤ ε

variable [Ground] {ι : Type} [Finite ι]

structure OverNumbers (X : L.Sub ι) : Prop where
  field : field matrices X
  fixed : ∀ᶠ σ in 𝓝 1, translate matrices 0 σ X = X

def spot (s : Option Nat.Primes) : L.Div := s.elim matrices.infty matrices.splitting.div

abbrev time (t : ℝ) : Z := (.ofAdd t, 1)

end Arakelov.Places
