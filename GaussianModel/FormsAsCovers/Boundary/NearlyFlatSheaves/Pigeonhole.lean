import GaussianModel.FormsAsCovers.Boundary.NearlyFlatSheaves.KernelFiltration

noncomputable section
namespace FormsAsCovers.Boundary.Flat
open CategoryTheory Limits Real RamanujanBound RamanujanBound.Axes RamanujanBound.Axes.Large Grand.GradedComplexes FormsAsCovers.Tests FormsAsCovers.Tests.Mods FormsAsCovers.Boundary.Tower Finset
open RamanujanBound.Descent (cone ext_cone)
variable {G B S : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜]
  {r : ℕ} {𝔸 : Axes 𝒜 r} {R : Type} [Ring R] [BigLength R] {σ : Stability (𝔸.Mod R)} {y z K Y : Form 𝒜} {Z : Set (Form 𝒜)} {θ ε κ : ℝ} {M N X : 𝔸.Mod R}
  {t : 𝔸.Mod R → ℝ} {m n : ℕ}

variable (y t) in
def Adds : Prop := ∀ ⦃A X C : 𝔸.Mod R⦄, IsExt A X C → Nil y A.obj → Nil y C.obj → t X = t A + t C

theorem Adds.zero (h : Adds y t) (o : IsZero X) : t X = 0 :=
  have k := (nilClass y).zero (FinPart.isZero_iff.1 o); by simpa using h (.id_zero X o) k k

variable (σ y z K Z t ε m) in
def BoundedOnLadders : Prop := ∀ θ ∈ Set.Ico 0 π, ∀ A : Ladder y σ.toSlicing (θ - π / 2), σ.Between θ (θ + π / 2) (A.Q 0) → (∀ k, Within K Z (A.Q k)) →
  |t (A.Q 0)| ≤ ε * σ.mass (A.Q 0) + m * (∑ k ∈ range m, σ.mass (cone (A.e k)) + σ.mass (res z (A.Q 0)))

variable (fy : IsFlat σ y.g) (fz : IsFlat σ z.g) (resp : Respects σ K Z) (add : Adds Y t)
  (lies : ∀ {n} {X : 𝔸.Large R}, Avoids K X → Kills (y ^ n) (𝟙 X) → Nil Y X) (on : BoundedOnLadders σ y z K Z ε t m) (pos : 0 ≤ ε) (p : 0 < κ) (l : κ ≤ π / 4)
include fy fz resp add lies on pos p l

end FormsAsCovers.Boundary.Flat
