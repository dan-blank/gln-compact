import GaussianModel.FormsAsCovers.PresentedModules.ThickComplexes.Complex
import GaussianModel.FormsAsCovers.PresentedModules.Heart.StructureSheaf
import GaussianModel.FormsAsCovers.RankModules.Koszul.NarrowSections
import GaussianModel.FormsAsCovers.SheavesAsTuples.FlatSubspaces.Main

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FormsAsCovers.Language.Thick
open CategoryTheory Limits RamanujanBound RamanujanBound.Axes Filter Topology FormsAsCovers.Tests FormsAsCovers.Labels.Koszul Grand Grand.GradedComplexes

open GaussianFoundations GaussianFoundations.Laurent
variable {P A : Type} [Ring A] {Y : Tests.Space P} {d : ℕ} (F : Filtration Y d A) (H : Y.Convex)

variable {F} [MulSemiringAction Laurent.Sym A] [Nominal A] (swaps : HasSwaps F) (comm : ∀ {S} {a b : A}, Lies S a → Lies Sᶜ b → Commute a b)
include comm in
theorem exists_sites (x : F.Alg H) : ∃ S : Set Site, S.Countable ∧ ∀ g : Y.under H, ∀ s ∈ F.sec g, Lies Sᶜ s → Commute (F.of g s) x := by
  induction x using DirectSum.Decomposition.inductionOn (F.deg H) with
  | zero => exact ⟨∅, Set.countable_empty, fun _ _ _ _ => .zero_right _⟩
  | add _ _ p q =>
    obtain ⟨⟨S, c, p⟩, T, k, q⟩ := And.intro p q
    exact ⟨S ∪ T, c.union k, fun g s m l => (p g s m (l.mono (by simp))).add_right (q g s m (l.mono (by simp)))⟩
  | homogeneous x =>
    obtain ⟨b, n, e⟩ := Filtration.exists_of x.2
    obtain ⟨S, -, c, k⟩ := (Nominal.lies b).exists_countable
    exact ⟨S, c, fun g s m l => by rw [← e, commute_iff_eq, ← Filtration.of_mul n m rfl, ← Filtration.of_mul m n (add_comm ..), (comm k l).eq]⟩

def narrow (unit : ∀ {U}, U ∈ Y.Convex → ∃ s ∈ F.sec U, IsUnit s) : Narrow (F.deg H) (F.axes H).h where
  sec δ := F.of (δ • Y.polar H) '' {s | s ∈ F.sec ↑(δ • Y.polar H) ∧ IsUnit s}
  mem := by rintro _ _ ⟨_, -, rfl⟩; exact Filtration.of_mem ..
  nonempty p := .image _ (unit (Y.Convex.smul_mem p.le H.2))
  mul := by
    rintro δ ε _ _ ⟨s, ⟨m, u⟩, rfl⟩ ⟨t, ⟨n, v⟩, rfl⟩
    have e : ε • Y.polar H + δ • Y.polar H = (δ + ε) • Y.polar H := by module
    exact ⟨t * s, ⟨e ▸ F.mul n m, v.mul u⟩, Filtration.of_mul n m e⟩
  fresh := by
    rintro δ _ ⟨s, ⟨m, u⟩, rfl⟩ T
    choose S c k using exists_sites (F := F) H comm
    obtain ⟨γ, -, l⟩ := Lies.exists_copy (x := (0 : A)) (.of_fixed smul_zero) (T.countable_toSet.biUnion fun x _ => c x) (Nominal.lies s)
    obtain ⟨θ, a, θ', b, -, e⟩ := swaps γ s
    have q : F.of (δ • Y.polar H) (γ • s) = F.of (0 : Y.under H) θ * F.of (δ • Y.polar H) s * F.of 0 θ' := by
      rw [← Filtration.of_mul (g := 0) a m (zero_add _), ← Filtration.of_mul (g' := 0) (by simpa using F.mul a m) b (add_zero _), e]
    exact ⟨_, Filtration.of_mem 0 θ, _, Filtration.of_mem 0 θ', ⟨_, ⟨swaps.copy γ m, u.map (MulSemiringAction.toRingHom _ A γ)⟩, q⟩,
      fun x i => q ▸ k x _ _ (swaps.copy γ m) (l.mono (Set.compl_subset_compl.2 (Set.subset_biUnion_of_mem (u := S) i)))⟩

variable {K : Type} [OpField K] [Algebra ℚ K] (T : Tower K d P) (H : T.space.Convex)

omit [Algebra ℚ K] in
theorem commute_tower {S} {a b : T.Ring} (p : Lies S a) (q : Lies Sᶜ b) : Commute a b :=
  funext fun i => Apart.commute ⟨S, p.of fun _ h => congrFun h i, q.of fun _ h => congrFun h i⟩

instance : MulSemiringAction Laurent.Sym (ℕ → T.Ring) where
  toMulAction := Pi.mulAction _
  smul_zero γ := funext fun _ => smul_zero (A := T.Ring) γ
  smul_add γ a b := funext fun i => smul_add γ (a i) (b i)
  smul_one γ := funext fun _ => smul_one γ
  smul_mul γ a b := funext fun i => smul_mul' γ (a i) (b i)

variable (H : (T.space.family ℕ).Convex)

end FormsAsCovers.Language.Thick
