import GaussianModel.FormsAsCovers.Boundary.GenericSheaves.Cuts.Defs

noncomputable section

namespace FormsAsCovers.Boundary.Long

open CategoryTheory RamanujanBound RamanujanBound.Axes Grand.GradedComplexes FormsAsCovers.Tests FormsAsCovers.Tests.Mods Boundary.Flat Filter

structure Model (P : Type) (r n₀ : ℕ) where
  (G B S : Type)
  [group : AddCommGroup G]
  [dec : DecidableEq G]
  [ring : Ring B]
  [set : SetLike S B]
  [sub : AddSubgroupClass S B]
  𝒜 : G → S
  [graded : GradedRing 𝒜]
  𝔸 : Axes 𝒜 r
  [module : Module ℝ G]
  K : Cox 𝔸 P
  reg : RegularFrom 𝔸 n₀

attribute [instance] Model.group Model.dec Model.ring Model.set Model.sub Model.graded Model.module

instance : Nonempty Vals := have ⟨R, _, _, ⟨_⟩⟩ := exists_values; ⟨⟨R⟩⟩

variable {P : Type} {r n₀ : ℕ} [NeZero r] {Y : Space P} {u : P → ℝ}

abbrev Model.T (M : Model P r n₀) (v : Vals) : Sheaves P := M.K.sheaves M.reg v.R

def Model.test (M : Model P r n₀) (test : ∀ T : Sheaves P, (T.Ob → ℝ) → T.Ob → ℝ) (v : Vals) : (M.T v).Ob → ℝ := test _ fun X => (Cox.IsomorphismClass.out X).obj.chi 0

variable (Y r n₀) in
def models : Filter (Model P r n₀) where
  sets := {U | ∃ s ∈ Y.rich, ∀ M : Model P r n₀, (∀ v, M.T v ∈ s) → M ∈ U}
  univ_sets := ⟨_, univ_mem, by simp⟩
  sets_of_superset := fun ⟨s, m, h⟩ l => ⟨s, m, fun M k => l (h M k)⟩
  inter_sets := fun ⟨_, m, h⟩ ⟨_, m', h'⟩ => ⟨_, inter_mem m m', fun M k => ⟨h M (k · |>.1), h' M (k · |>.2)⟩⟩

instance : CountableInterFilter (models r n₀ Y) := ⟨fun S c h => by
  choose s m k using h
  exact ⟨_, (countable_bInter_mem c).2 m, fun M all U e => k U e M fun v => Set.mem_iInter₂.1 (all v) U e⟩⟩

@[simps] def Ground.plus (W : Ground P) (u : P → ℝ) : Ground P := ⟨W.τ, fun m => W.z m + 2 ^ m • u⁺, W.band_nonneg,
  fun m => add_nonneg (W.nonneg m) (nsmul_nonneg (posPart_nonneg _) _), fun m => by grw [add_add_add_comm, W.grows, pow_succ, mul_two, add_smul]⟩

end FormsAsCovers.Boundary.Long
