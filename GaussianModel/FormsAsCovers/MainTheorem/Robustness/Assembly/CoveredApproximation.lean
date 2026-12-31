import GaussianModel.FormsAsCovers.MainTheorem.Robustness.Assembly.SheetData
import GaussianModel.FormsAsCovers.MainTheorem.Robustness.Assembly.LevelData
import GaussianModel.FormsAsCovers.MainTheorem.Fibres.Refinement.Skoda
import GaussianModel.FormsAsCovers.MainTheorem.FarBound.Wild.Square.ProductFreeLattice

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace FormsAsCovers.Summit.Robustness.Whole
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Laurent Grand Grand.Limit Filter Topology Far.Halves Tests.Filtration Values Finset
open Grand.Variety (od ev emb)
open QuaternionForms (Rk)
open Ranks (koszulHomologyLength₃ weight)
open scoped Grand.Volume ENNReal
variable {P ι : Type} [Divisors P] {d N K : ℕ} {X : Summit.Model P d} {H : (convex P).Convex} {η : ℝ}

section
variable (𝒰 : Ultrafilter ι) {𝕋 : ι → Summit.Near.EvenSiteBaseChange X.self} {h : ι → Deg H} (am : ∀ i, Transport.IsAmple (X.self.all.rich H) (h i)) (κ : ι → Ranks.Kind (X.self.all.deg H))

variable (N η) in
def IsAdmissibleSetting (D : ι → Set (P → ℝ)) (M : ∀ i, (stage (𝕋 i) (am i) (κ i)).Mod) : Prop := ∃ (Γ : ∀ i, Bed H (𝕋 i)) (M' : ∀ i, (stage (𝕋 i) (am i) (κ i)).Mod) (f : ∀ i, M i ⟶ M' i),
  IsUniform 𝒰 (H := fun _ => H) h N Γ ∧ ∀ᶠ i in 𝒰, Covers (Γ i) (D i) (h i) N η (M' i) ∧ ∀ n ∈ Icc 1 N, RamanujanBound.isoError ((f i).app (n • h i)) ≤ η

end

def IsBaseLattice (𝕋 : Summit.Near.EvenSiteBaseChange X.self) (M : RamanujanBound.GrMod (X.self.all.deg H) (ModuleCat.{0} 𝕋.base.Cᵐᵒᵖ)) : Prop :=
  ∃ (Γ : Bed H 𝕋) (j : _), Γ.G = ⊤ ∧ Γ.R.IsRowMatrixModel M j ∧ ∀ a v ω, 0 ≤ v.1 ∨ IsConvex v.1 → 0 ≤ ω → Hall Γ.R a v ω

theorem val_one {g : Deg H} (z : 0 ≤ g.1) : ev (X.self.fn (X.self.all.value (X.self.all.of g 1))) = 1 := by rw [value_of (X.self.all.one z), map_one, map_one]

theorem dim_le {𝕋 : Summit.Near.EvenSiteBaseChange X.self} {Γ : Bed H 𝕋} {M j a} (of : Γ.R.IsRowMatrixModel M j) (good : Γ.G a) : .ofReal (Γ.R.dim a) ≤ Rk (⊤ : Submodule 𝕋.base.Cᵐᵒᵖ (M.obj a)) ⊥ :=
  (QuaternionForms.Mx.Rk_img _).ge.trans ((Rk.triangle _ (j a).range _).trans (by simpa [(of.shows good).dense] using Rk.map_le (j a) ⊤ ⊥))

structure IsOdd (𝕋 : Summit.Near.EvenSiteBaseChange X.self) (S : Loom X) (v : Parts 𝕋.base.Cᵐᵒᵖ (UltraPower X.F tripleUltrafilter) ι) where
  j : UltraPower X.F tripleUltrafilter →ₒ 𝕋.base.Fn
  ρ : 𝕋.base.Fn →+* Module.End 𝕋.base.Cᵐᵒᵖ v.V
  eq (φ ξ) : ρ (j φ) ξ = φ • ξ
  same (s) : j (S.pairing.ι s) = 𝕋.change.hom s
  closed : QuaternionForms.Saturated (⊥ : Submodule 𝕋.base.Cᵐᵒᵖ v.V)
  injects ⦃N A : Type⦄ [AddCommGroup N] [AddCommGroup A] [Module 𝕋.base.Cᵐᵒᵖ N] [Module 𝕋.base.Cᵐᵒᵖ A] ⦃ρ : 𝕋.base.Fn →+* Module.End 𝕋.base.Cᵐᵒᵖ N⦄ ⦃mul : S.U →+ N →ₗ[𝕋.base.Cᵐᵒᵖ] A⦄ ⦃act⦄ :
    S.IsProduct (ρ <| j ·) mul act → S.Injects 𝕋.base.C mul j ρ
  spans (b) : Rk (v.W b) (.span _ {ξ ∈ v.W b | ∀ c : 𝕋.base.C, ρ (emb _ _ (ev (ev (od (ev c))))) ξ = MulOpposite.op (ev c) • ξ}) = 0

theorem spans_blocks {R V J C : Type} [Ring R] [AddCommGroup V] [Module R V] [Fintype J] (G : QuaternionForms.Gauge R) {W : Submodule R V} {f : C → Module.End R V} {r : C → R} (p : J → Prop)
    (h : G W (.span R {ξ ∈ W | ∀ c, f c ξ = r c • ξ}) = 0) : letI U := Submodule.pi .univ fun x => ⨆ _ : p x, W
    G U (.span R {ξ ∈ U | ∀ c, (f c).compLeft J ξ = r c • ξ}) = 0 := by
  classical
  refine bot_unique (le_trans (G.anti_right ?_) ((G.pi _ fun x => ⨆ _ : p x, .span R {ξ ∈ W | ∀ c, f c ξ = r c • ξ}).trans (sum_eq_zero fun x _ => ?_)).le)
  · refine Submodule.iSup_map_single.ge.trans (iSup_le fun x => Submodule.map_le_iff_le_comap.2 (iSup_le fun k => Submodule.span_le.2 fun ξ l => ?_))
    refine Submodule.subset_span ⟨Submodule.le_comap_single_pi (fun x => ⨆ _ : p x, W) (Submodule.mem_iSup_of_mem k l.1), fun c => funext fun y => ?_⟩
    obtain rfl | ne := eq_or_ne y x; exacts [by simpa using l.2 c, by simp [ne]]
  by_cases e : p x <;> simp only [e, iSup_true, iSup_false]; exacts [h, G.eq_zero le_rfl]

set_option maxHeartbeats 800000 in
theorem IsOdd.isBed {𝕋 : Summit.Near.EvenSiteBaseChange X.self} {S : Loom X} {v : Parts _ _ ι} (o : IsOdd 𝕋 S v) (big : 0 ≤ H.1)
    (full : ∀ b c, ∀ ξ ∈ v.W b, emb (UltraPower X.k tripleUltrafilter) (UltraPower X.F tripleUltrafilter) c • ξ ∈ v.W b) {M}
    (h : Blocks (𝒜 := X.self.all.deg H) S.pairing S.gens (fun x => ev (X.self.fn (X.self.all.value x))) v M) : IsBaseLattice 𝕋 M := by
  obtain @⟨J, β, _, act, left, m, e, b, p, D, χ, F, fin, rows, comm, rfl⟩ := h
  have product : S.IsProduct (onColumns J o.ρ <| o.j ·) m _ := (S.isProduct o.eq left).pi e
  have zero (a) : ((Sub.sum ∅ id : Sub (X.self.all.deg H) χ).row a).comap (F.row a).subtype = (F.row a).subtype.ker := congrArg _ iSup_emptyset
  have range (a) := (Submodule.range_liftQ _ _ (zero a).le).trans (F.row a).range_subtype
  refine product.exists_hall_product_free_lattice 𝕋 big (fun U z ξ k => funext fun x => o.closed (bot_unique (by simpa [z] using Rk.map_le (.proj x) U ⊥)) (Submodule.mem_map_of_mem (f := .proj x) k))
    (o.injects product) o.same (W := fun i => .pi .univ fun x => ⨆ _ : p i x, v.W (b i)) (D := D) (fun i c ξ k x t => ?_) (fun i => spans_blocks Rk (p i) (o.spans (b i)))
    (Summit.Model.exists_convex_ge (H := H)) _ (fun a => Submodule.liftQ _ _ (zero a).le) (fun a => LinearMap.ker_eq_bot.1 (Submodule.ker_liftQ_eq_bot' _ _ (zero a)))
    (fun a => (range a).trans (rows a)) (fun a => (congrArg (Rk · ⊥) (range a)).trans_ne (fin a)) fun {a b s} k => (Sub.cls_surjective a).forall.2 fun ξ => ?_
  · replace k := k x t
    by_cases e : p i x <;> simp only [e, iSup_true, iSup_false] at k ⊢
    exacts [Set.mem_of_eq_of_mem (o.eq ..) (full _ c _ k), (congrArg (o.ρ _) k).trans (map_zero _)]
  rw [Sub.act_cls (of_mem ..)]
  exact DFunLike.congr_fun ((comm _).trans (by rw [value_of k])) ξ.1

variable {Ω : Lin} [World Ω] [Arith Ω] {n : ℕ} [HasField n] [NeZero n] [NeZero (2 * frank n - 2)] {c : Blur.ModuleRanks.Setup Ω n} {P₀ : Type} [Divisors P₀] {d₀ : ℕ}
  [NeZero d] {X₀ : Summit.Model P₀ d₀} {π : (P₀ → ℝ) →ₗ[ℝ] P → ℝ} {half : Half X₀ X π} {Q : ℕ → P₀ → ℝ} (R : Rays half Q H) (B : half.AveragingModelData c.M.X Q)
  {𝕋 : Level → Summit.Near.EvenSiteBaseChange X.self} {U : Set (X.self.all.Alg H)} {Z : Level → Set (RamanujanBound.Axes.Form (X.self.all.deg H))} {N' : ℕ} {pos : 0 < N'} {𝓑 : Finset ℕ}
  {mem : ∀ t ∈ Icc 1 N', t * R.k ∈ 𝓑} {T : ℚ} {m : NNReal}

end FormsAsCovers.Summit.Robustness.Whole
