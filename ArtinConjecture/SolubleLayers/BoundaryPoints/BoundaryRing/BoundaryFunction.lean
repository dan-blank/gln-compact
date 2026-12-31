import ArtinConjecture.SolubleLayers.BoundaryPoints.FlatBasic
import ArtinConjecture.SolubleLayers.BoundaryPoints.Layers.Tori

noncomputable section
namespace ArtinSoluble.D.BoundaryPointRing
open Lines Filter Topology
open PadicHodge (Qp)
open P (Chars ev coord)
variable {p : ℕ} [hp : Fact p.Prime] {D : Fields p} {Y : Data D} {L : D.TotallyRealLayer} {C σ ι : Type} [NormedField C] [NormedAlgebra (Qp p) C]
  [Fintype σ] {Z : Zeta Y C} {𝒯 𝒯' : Torus Y L} {η : L.G →* (Qp p)ˣ} {T : Set (Place p)} {F : L.G → ℤ_[p]}

variable (T) in
structure Adm (w : L.G → Qp p) : Prop where
  cont : Continuous w
  inv : ∀ a b, (∀ l ∈ Homs L.K T, l a = l b) → w a = w b
  le : ∀ g, ‖w g‖ ≤ 1

variable {w w' : L.G → Qp p}

theorem Adm.mul (h : Adm T w) (k : Adm T w') : Adm T fun g => w g * w' g :=
  ⟨h.cont.mul k.cont, fun a b e => by rw [h.inv a b e, k.inv a b e], fun g => (norm_mul_le_of_le (h.le g) (k.le g)).trans (by simp)⟩

variable (I : Imports Z) (hT : IsLevel L.K T) (le : 𝒯.S ⊆ T)
include I hT le

variable (hη : L.IsCyc η) (hF : L.OnTame T F) (x : Y.Pt)
include hη hF

end ArtinSoluble.D.BoundaryPointRing
