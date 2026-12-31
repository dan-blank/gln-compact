import Mathlib

universe u

namespace Ultrapatching
open IsLocalRing

abbrev Tr (O : Type u) [CommRing O] (b : ℕ) := MvPowerSeries (Fin b) O
abbrev PatchingPowerSeriesRing (O : Type u) [CommRing O] (b q : ℕ) := MvPowerSeries (Fin b ⊕ Fin q) O
abbrev PatchedDeformationRing (Rloc : Type u) [CommRing Rloc] (g : ℕ) := MvPowerSeries (Fin g) Rloc
noncomputable def aIdeal (O : Type u) [CommRing O] (b q : ℕ) : Ideal (PatchingPowerSeriesRing O b q) :=
  Ideal.span (Set.range MvPowerSeries.X)
abbrev Delta (l : ℕ) {q : ℕ} (e : Fin q → ℕ) := ∀ i, ZMod (l ^ e i)
abbrev GroupAlgebraOverPowerSeries (O : Type u) [CommRing O] (b l : ℕ) {q : ℕ} (e : Fin q → ℕ) :=
  AddMonoidAlgebra (Tr O b) (Delta l e)

variable (O Rloc RS M : Type u) [CommRing O] [CommRing Rloc] [CommRing RS] [AddCommGroup M]
  [Algebra O Rloc] [Algebra Rloc RS] [Module RS M]

structure Level (l b q g s j : ℕ) where
  e : Fin q → ℕ
  le_e : ∀ i, j ≤ e i
  δ : Fin q → Delta l e
  δ_gen : AddSubgroup.closure (Set.range δ) = ⊤
  θ : PatchingPowerSeriesRing O b q →+* GroupAlgebraOverPowerSeries O b l e
  θ_T : ∀ t : Tr O b, θ (MvPowerSeries.rename Sum.inl t) = AddMonoidAlgebra.single 0 t
  θ_y : ∀ i, θ (1 + MvPowerSeries.X (Sum.inr i)) = AddMonoidAlgebra.single (δ i) 1
  RT : Type u
  [ring : CommRing RT]
  [alg : Algebra Rloc RT]
  α : GroupAlgebraOverPowerSeries O b l e →+* RT
  α_O : ∀ o : O, α (algebraMap O _ o) = algebraMap Rloc RT (algebraMap O Rloc o)
  φ : PatchedDeformationRing Rloc g →ₐ[Rloc] RT
  φ_surj : Function.Surjective φ
  π : RT →ₐ[Rloc] RS
  π_surj : Function.Surjective π
  π_a : ∀ i, π (α (θ (MvPowerSeries.X i))) = 0
  MT : Type u
  [grp : AddCommGroup MT]
  [mod : Module RT MT]
  basis : Fin s → MT
  free : Function.Bijective fun c : Fin s → GroupAlgebraOverPowerSeries O b l e => ∑ i, α (c i) • basis i
  η : MT →+ M
  η_surj : Function.Surjective η
  η_smul : ∀ (r : RT) (m : MT), η (r • m) = π r • η m

structure Patched (b q g s : ℕ) where
  ψ : PatchingPowerSeriesRing O b q →ₐ[O] PatchedDeformationRing Rloc g
  φ : PatchedDeformationRing Rloc g →ₐ[Rloc] RS
  φ_surj : Function.Surjective φ
  φψ_a : ∀ a ∈ aIdeal O b q, φ (ψ a) = 0
  Minf : Type u
  [grp : AddCommGroup Minf]
  [mod : Module (PatchedDeformationRing Rloc g) Minf]
  basis : Fin s → Minf
  free : Function.Bijective fun c : Fin s → PatchingPowerSeriesRing O b q => ∑ i, ψ (c i) • basis i
  η : Minf →+ M
  η_surj : Function.Surjective η
  η_smul : ∀ (r : PatchedDeformationRing Rloc g) (m : Minf), η (r • m) = φ r • η m
  η_ker : ∀ m, η m = 0 ↔
    m ∈ ((aIdeal O b q).map ψ • ⊤ : Submodule (PatchedDeformationRing Rloc g) Minf)

attribute [instance] Level.ring Level.alg Level.grp Level.mod Patched.grp Patched.mod

structure IsCNL (A : Type u) [CommRing A] [IsLocalRing A] : Prop where
  noeth : IsNoetherianRing A
  complete : IsAdicComplete (maximalIdeal A) A
  finite : Finite (ResidueField A)

end Ultrapatching
