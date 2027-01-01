import GaussianModel.MaassForms.TwoLegs.Theta.Sections
import GaussianModel.MaassForms.TwoLegs.Ideles.AdeleMatrices
import GaussianModel.MaassForms.RichFields.MixtureHeight

noncomputable section
namespace Maass.Legs.Theta
open GaussianFoundations GaussianFoundations.Galois Filter Topology Finset Line Adelic NumberField.mixedEmbedding
open GaussianFoundations.Ideles (Idele Adele arch site)
open scoped Classical Pointwise

variable {ℓ : ℕ} [Fact ℓ.Prime] {τ : Scale} {F E : Type} [Field F] [NumberField F] [NormedField E] {L k : Lin} [World L] [Tensor k] {𝒱 : Ultrafilter ℕ}
  (Q : Quadratic ℓ E) (𝓦 : Wide τ F L) (hat : Point (FieldUltrapower 𝒱 L) k) (emb : SitedFieldEmbedding L k) (C : Curve k (Shift ℓ) (Plane ℓ))

structure Setting extends AutomorphicFormDictionary Q F where
  le : (𝒱 : Filter ℕ) ≤ atTop
  bridge : Bridge (FieldUltraproduct.ultra 𝒱 _) hat 𝓦.toMatrices z C
  const (α : Type) [Finite α] (X : L.Sub α) : hat (ulim 𝒱 fun _ => X) = emb X
  P₀ : Pattern L (Fin 2 → ℝ)
  δ : ℝ
  balanced : P₀.Balanced δ

variable {Q 𝓦 hat emb C}

namespace Setting
variable (S : Setting Q 𝓦 hat emb C) {v w : Plane ℓ} {s ε c : ℝ}

theorem exists_sites : ∃ (R : Set Site) (u : Dial L), R.Countable ∧ Disjoint R u.sites ∧ ∀ y, On R (S.P₀ y) := by
  choose R c o using fun Y : L.Sub Unit => exists_on Y
  have k := S.P₀.finite.countable.biUnion fun Y _ => c Y
  have : MeasureTheory.IsProbabilityMeasure (MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) 1)) := ⟨by simp⟩
  obtain ⟨u, T, l, n, t, d, on⟩ := exists_neutral_label (L := L) (MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) 1)) k
  exact ⟨_, ⟨u, l, n, T, t, on⟩, k, d, fun y => On.mono (o _) (Set.subset_biUnion_of_mem (u := R) ⟨y, rfl⟩)⟩

def R : Set Site := S.exists_sites.choose
def dial : Dial L := S.exists_sites.choose_spec.choose
def P : Pattern L (mixedSpace F) := S.P₀.comap S.real

def μ (v : Plane ℓ) : L.Sub Unit := if v ∈ S.integral then S.P₀ (re v) else ⊤

def V (v : Plane ℓ) : Cl F → ℝ → L.Sub Unit := S.P.box 𝓦.toMatrices S.dial (S.lift v)

def Θ (v : Plane ℓ) (c : Cl F) (s : ℝ) : k.Sub Unit := red hat fun m => S.V v (c * (S.π : Cl F) ^ m) s

variable (ℓ) in
def ball : Set (Plane ℓ) := (exists_compact_mem_nhds (0 : Plane ℓ)).choose

def B : Set (Plane ℓ) := {v | ∀ w, w - v ∈ ball ℓ → S.μ w = ⊤}

variable [ExactLines]

variable [Boxes]

end Setting
end Maass.Legs.Theta
