import ArtinConjecture.AllFields.EveryField.Operators.TestVectors.PartialKernel.TensorAction
import ArtinConjecture.AllFields.EveryField.Operators.TestVectorDefs
noncomputable section
set_option linter.unusedSectionVars false
open scoped Classical
open Matrix Topology Function Filter
namespace ArtinAllFields.EF.Op.TestVectors₂.PartialKernel
open Ch ArtinAllFields.Cx Lc
open ArtinSoluble.L.Loc (Curve Model Z2)
open ArtinSoluble.L.Op (Quad)
open ArtinSoluble.C.Rec (Pole)
open IsLocalRing (maximalIdeal)
variable {p : ℕ} [Fact p.Prime] {𝔈 : Curve p} {k : Type} [Field k] [NumberField k] {Q : Quad p k 𝔈} {K : IntermediateField ℚ ArtinSoluble.Qb} [NumberField K] [Algebra k K]
  {P : Type} [Fintype P] [DecidableEq P] {𝒦 : P → ArtinSoluble.L.PField p} [∀ v, FiniteDimensional ℚ_[p] (𝒦 v)] {F : ∀ v, Model 𝔈 (𝒦 v)} {N : ℕ} [NeZero N]
  [Fact (7 ≤ p)] {Λ : Type} [CommRing Λ] [IsLocalRing Λ] [IsNoetherianRing Λ] [IsAdicComplete (maximalIdeal Λ) Λ] [ArtinSoluble.PComplete p Λ] [Algebra (Witt p) Λ]
  {A A' : Type} [CommRing A] [Algebra Λ A] [CommRing A'] [Algebra Λ A']
  {𝔰 : Stage Q K F} {u : P} {R B ι : Type} [CommRing R] [Ring B] [Algebra R B] [TopologicalSpace B] [DiscreteTopology B]

theorem hasSum_map_of_fsum {x : ι → A} {y} (h : FSum Λ x y) (ℓ : A →+ B) (c : ContinuousOnFG Λ ℓ) : HasSum (fun i => ℓ (x i)) (ℓ y) := by
  obtain ⟨C, fg, h⟩ := h
  obtain ⟨n, z⟩ := c C fg
  exact tendsto_const_nhds.congr' ((h n).mono fun s m => by simpa [sub_eq_zero] using z _ m)

variable {τ₀ : Off Λ 𝔰 A u} {j : Z2 p →+* R} {J : Subgroup (GL (Fin N) (𝒦 u))} {σ : GL (Fin N) (𝒦 u) → B} {t : A → Pole p ((F u).Idx N) → B} (ht : τ₀.IsVec j J σ t)
include ht

variable (sep : ∀ b : B, (∀ e : ℕ, (p : B) ^ e ∣ b) → b = 0)
include sep

end ArtinAllFields.EF.Op.TestVectors₂.PartialKernel
