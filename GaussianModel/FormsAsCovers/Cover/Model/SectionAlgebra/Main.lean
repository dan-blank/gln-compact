import GaussianModel.FormsAsCovers.Cover.Model.SectionAlgebra.ConvexDivisorSections
import GaussianModel.FormsAsCovers.Cover.Model.SectionAlgebra.CompositumVarieties
import GaussianModel.FormsAsCovers.Period.Divisors.Compositum
import GaussianModel.FormsAsCovers.ShtukaGraph.Measure.ToricNumberLimits

namespace FormsAsCovers.Cover.Model
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Laurent Grand Filter FormsAsCovers.Powers FormsAsCovers.Graph Grand.Limit
open Grand.Volume (Exact)
open Grand.Variety (late emb HasPoints)
open FormsAsCovers.Tests (Stage)
open scoped Grand.Volume
noncomputable section
variable {Γ P E : Type} [Group Γ] [MulAction Γ P] [AddCommGroup E] {d m : ℕ} [Meets d P]

structure Sections (K : Type) [OpField K] {F : Type} [OpField F] (val : P → Val E) (Mono : E → (ℕ → F) → Prop) (σ : Γ → F →ₒ F) (move : Γ → E →+ E) where
  A : Type
  [ring : Ring A]
  [action : MulSemiringAction Γ A]
  all : Tests.Filtration (allConvex P) (d + 1) A
  whole : all.X = 0
  smul_mem (g : Γ) {D s} : s ∈ all.sec D → g • s ∈ all.sec (D <| g⁻¹ • ·)
  lim : UltraPower F late →+* A
  injective : Function.Injective lim
  smul_lim (g : Γ) (a) : g • lim a = lim (UltraPower.map late (σ g) a)
  lim_mem {φ a} : Mono φ a → lim (.mk late a) ∈ all.sec (val · φ)
  unit : AddChar E A
  commute (φ s) : Commute (unit φ) s
  smul_unit (g : Γ) (φ) : g • unit φ = unit (move g φ)
  unit_mem (φ) : unit φ ∈ all.sec (val · φ)
  tower {u : Set (P → ℝ)} {t : Set (A × (P → ℝ))} : u.Countable → u ⊆ units P → t.Countable → (∀ p ∈ t, p.1 ∈ all.sec p.2) →
    ∃ (S : ℕ → Stage K P) (big : _) (π : A ≃+* (Stage.tower S big).Ring), (∀ v ∈ u, ∀ᶠ n in late, (S n).Has v) ∧
      (∀ p ∈ t, π p.1 ∈ (Stage.tower S big).sec p.2) ∧ ∀ D s, π s ∈ (Stage.tower S big).sec D → s ∈ all.sec D

attribute [instance] Sections.ring Sections.action

variable {Ω : Lin} [Tensor Ω] [Complete Ω] [Products Ω] {k : SubField Ω} [Exact k] {J : Type} [Fintype J] [DecidableEq J] {𝓕 : J → Powers.Factor} {φ : Powers.Flow k}
  {𝓚 : Compositum 𝓕 φ} {R : ∀ j, (𝓕 j).Ruler} {𝓢 : 𝓚.smallness.Stable late (𝓚.ruler R)} [Module ℚ E] {f : E →+ ∀ j, (𝓕 j).E}

section
variable {e : 𝓢.D = m} {𝒮 : Scalars (Op Ω) E (Op k.lin)} {V V' : Submodule ℚ E}

abbrev Chart.piece (A : Chart 𝓢 f e 𝒮 V) : Piece (Op k.lin) (UltraPower 𝒮.G late) ((𝓚.numbers 𝓢 e).comap f) where
  V := V
  X := A.X
  numbers := A.numbers.trans (JointVariety.comap_comap ..).symm
  iso := .ofBijective (UltraPower.map late A.hom) ⟨OpHom.injective _, (UltraPower.mk_surjective late).forall.2 fun s =>
    let ⟨t, e⟩ := A.onto.comp_left s; ⟨.mk late t, e ▸ UltraPower.map_mk ..⟩⟩

theorem Chart.Maps.piece {A : Chart 𝓢 f e 𝒮 V} {B : Chart 𝓢 f e 𝒮 V'} {σ g γ} (t : Twist 𝓢 f 𝒮 σ g γ) (h : A.Maps γ g B) :
    Piece.Maps (UltraPower.map late γ) g A.piece B.piece := by
  obtain ⟨i, j, a, b, mem⟩ := h
  refine ⟨⟨(UltraPower.map late i).toRingHom, j, (UltraPower.mk_surjective late).forall.2 fun c => ?_, fun ψ => (UltraPower.map_diag ..).trans (congrArg _ ?_), mem⟩,
    (UltraPower.mk_surjective late).forall.2 fun _ => show UltraPower.map late i (UltraPower.map late A.hom _) = UltraPower.map late B.hom _ by simp [a], b⟩
  · simp [Variety.emb_mk, ← A.const, a, t.const, B.const]
  · change i (A.X.x ψ) = B.X.x _
    rw [← A.unit, a, t.unit, ← b, B.unit]

end

end
end FormsAsCovers.Cover.Model
