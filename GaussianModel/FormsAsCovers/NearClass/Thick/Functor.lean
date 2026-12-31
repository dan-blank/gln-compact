import GaussianModel.AllRanks.Complexes.ExactFunctorLength
import GaussianModel.Ramanujan.Pairing.TorsionFunctor.Chart
import GaussianModel.FormsAsCovers.SheafTests.Complexes.Gluing

noncomputable section

namespace FormsAsCovers.Near

open CategoryTheory Limits RamanujanBound RamanujanBound.Axes RamanujanBound.Axes.Large Grand Grand.GradedComplexes Tests Real
open RamanujanBound.Descent (cone tri_cone ext_cone)
open scoped ModuleCat.Algebra

section
variable {D : Type*} [Category D] [Preadditive D] [HasZeroObject D] [HasShift D ℤ] [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]
  {σ : Stability D} {Q : ObjectProperty D} {c : ℝ} {β : D → ℝ}

variable (σ Q c β) in
structure IsTestOn : Prop extends IsTriClass Q where
  lo (θ E) : Q E → Q (σ.lo θ E)
  add {X Y W} : IsExt X Y W → Q X → Q Y → Q W → β Y = β X + β W
  le {E} : Q E → |β E| ≤ c * σ.mass E

variable [IsTriangulated D] [Linear ℚ D] {P : Type*} [Category P] [Preadditive P] [Linear ℚ P] [EssentiallySmall.{0} P]

variable (σ c β) in
def Realises (F : P ⥤ D) : Prop := ∃ (C : LenCat ℚ) (Φ : P ⥤ C) (_ : Φ.Additive), (∀ i, len (Φ.obj i) = 2 * c * (σ.Z (F.obj i)).re + β (F.obj i)) ∧
  (∀ {i j} (f : i ⟶ j), σ.Between (-(π / 4)) (π / 4) (cone (F.map f)) → Mono (Φ.map f)) ∧ ∀ W : ShortComplex P, IsTri (F.map W.f) (F.map W.g) → (W.map Φ).ShortExact

end

variable {G B S : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜]
  {r : ℕ} {𝔸 : Axes 𝒜 r} {R : Type} [Ring R] [BigLength R] {s : Scale r} {σ : Stability (𝔸.Mod R)} {Q : ObjectProperty (𝔸.Mod R)} {c : ℝ} {β : 𝔸.Mod R → ℝ}

end FormsAsCovers.Near
