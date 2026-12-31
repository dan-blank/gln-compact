import GaussianModel.FormsAsCovers.NearClass.Lift.Koszul
import GaussianModel.AllRanks.LefschetzLift.ThickAmbientSpaces
import GaussianModel.AllRanks.Complexes.NullityRules
import GaussianModel.AllRanks.Variety.Defs

noncomputable section
namespace FormsAsCovers.Near.Lift
open RamanujanBound RamanujanBound.Axes Grand Grand.Variety GaussianFoundations.Laurent QuaternionForms Set Function
open Grand.Lift (Across Seen)
open GaussianFoundations.TestsBoundedBy (even odd)
variable {G B 𝕊 A : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike 𝕊 B] [AddSubgroupClass 𝕊 B] {𝒜 : G → 𝕊} [GradedRing 𝒜] {r : ℕ}
  {𝔸 : Axes 𝒜 r} [Ring A] {K : Type} [OpField K]

variable (𝔸 A) in
structure Frame where
  val : B →+* A
  nef : AddSubmonoid G
  mem : 𝔸.h ∈ nef
  absorbs (g : G) : ∃ n : ℕ, g + n • 𝔸.h ∈ nef
  central (i b) : Commute (val (𝔸.x i)) b
  span : ∃ b : _ → A, ∑ i, b i * val (𝔸.x i) = 1

abbrev Frame.h (𝔽 : Frame A 𝔸) : 𝔽.nef := ⟨𝔸.h, 𝔽.mem⟩

variable (𝔽 : Frame A 𝔸)

structure Ambient (K : Type) [OpField K] where
  σ : A →+* K
  S : Set Site
  countable : S.Countable
  subset : S ⊆ range odd
  lies (a) : Lies (S ∪ (range odd)ᶜ) (σ a)
  across (a b) : Across (range odd) (σ a) (σ b)
  scalar (i) : Lies S (σ (𝔽.val (𝔸.x i)))

structure Source (σ : A →+* K) (S : Set Site) where
  sec : 𝔽.nef → Submodule Kᵐᵒᵖ (ℕ → K)
  act_mem {g g' : 𝔽.nef} {a ξ} : a ∈ 𝒜 (g' - g) → ξ ∈ sec g → σ (𝔽.val a) • ξ ∈ sec g'
  exact (g) : Acyclic 𝔸 (σ.comp 𝔽.val) fun k => (sec (g + k • 𝔽.h) : Set (ℕ → K))
  chi : PolyFun G
  generators (g) : ∃ s : Finset (ℕ → K), .span Kᵐᵒᵖ s = sec g ∧ ∀ ξ ∈ s, ∀ i, Lies S (ξ i)
  rank (g) : (Rk (sec g) ⊥).toReal = chi g
  seen (g) : ∃ F, Seen (sec g) F

def point : PolyFun G := .mk 1 fun _ => ⟨1, by ext; simp [fwdDiff]⟩

@[simp] theorem point_apply (g : G) : point g = 1 := rfl

end FormsAsCovers.Near.Lift
