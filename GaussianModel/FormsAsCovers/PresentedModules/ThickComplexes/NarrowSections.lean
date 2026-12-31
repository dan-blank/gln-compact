import GaussianModel.FormsAsCovers.PresentedModules.ThickComplexes.Complex
import GaussianModel.FormsAsCovers.PresentedModules.Heart.StructureSheaf
import GaussianModel.FormsAsCovers.RankModules.Koszul.SmallAlgebra

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FormsAsCovers.Language.Thick
open CategoryTheory Limits RamanujanBound RamanujanBound.Axes Filter Topology FormsAsCovers.Tests FormsAsCovers.Labels.Koszul Grand Grand.GradedComplexes

section
variable {G B S : Type} [AddCommGroup G] [Module ℝ G] [DecidableEq G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜] {r : ℕ}
  {𝔸 : Axes 𝒜 r} {R : Type} [Ring R] [BigLength R]

theorem Narrow.isThickCx_of_mono (N : Narrow 𝒜 𝔸.h) (A : Ample 𝔸) {X : 𝔸.Mod R} {M} (i : X.obj ≅ (𝔸.of R).obj M) (good : ∀ g ∈ A.nef, 𝔸.Good M g)
    (mono : ∀ δ > 0, ∀ s ∈ N.sec δ, ∀ a, Mono (M.act a (a + δ • 𝔸.h) s)) : N.IsThickComplex X := N.of_small A fun g m _ j => .of_forall fun t p => by
  replace m := add_mem m (A.nef.smul_mem p.1.le A.mem)
  generalize g + t • 𝔸.h = a at *
  refine sub_eq_zero.2 ((N.injectiveAt_iff ..).1 fun ε p => eventually_mem_nhdsWithin.mono fun δ d s k => le_add_of_le_of_nonneg ?_ p.le).symm
  rw [len_coh, Large.cohomologyLength_congr₂ i, Large.cohomologyLength_of_good₂ (good a m)]
  split_ifs with e
  · have := mono δ d s k a
    rw [e, rank_model i (good a m) (good _ (add_mem m (A.nef.smul_mem (le_of_lt d) A.mem))),
      erank_act (HomologicalComplex.singleObjHomologySelfIso (.up ℤ) 0 M), imageLength_of_mono]
  · exact rank_nonneg _

def Narrow.HasFree (N : Narrow 𝒜 𝔸.h) (U : Set G) (f : G → ℝ) : Prop := ∃ (R : Type) (_ : Ring R) (_ : Algebra ℚ R) (_ : BigLength R)
  (M : GrMod 𝒜 (ModuleCat.{0} R)), (∀ δ, ∀ s ∈ N.sec δ, ∀ a, Mono (M.act a (a + δ • 𝔸.h) s)) ∧ ∀ g ∈ U, 𝔸.Good M g ∧ elen (M.obj g) = .ofReal (f g)

def Narrow.HasThickComplex (N : Narrow 𝒜 𝔸.h) (U : Set G) (f : G → ℝ) : Prop := ∃ (R : Type) (_ : Ring R) (_ : Algebra ℚ R) (_ : BigLength R) (O : 𝔸.Mod R),
  N.IsThickComplex O ∧ ∀ g ∈ U, ∀ j, O.obj.hl g j = if j = 0 then .ofReal (f g) else 0

theorem Narrow.HasFree.thick {N : Narrow 𝒜 𝔸.h} (A : Ample 𝔸) {f} : N.HasFree A.nef f → N.HasThickComplex A.nef f := fun ⟨R, _, a, _, M, mono, k⟩ =>
  have m (n : ℕ) := k _ (add_mem (zero_mem A.nef) (nsmul_mem A.mem n))
  ⟨R, _, a, _, ⟨(𝔸.of R).obj M, fin_of_good fun n => ⟨(m n).1, (m n).2.trans_ne ENNReal.ofReal_ne_top⟩⟩,
    N.isThickCx_of_mono A (.refl _) (fun g m => (k g m).1) fun δ _ => mono δ, fun g m j => (k g m).2 ▸ Large.cohomologyLength_of_good₂ (k g m).1 j⟩

theorem Narrow.HasFree.limit {N : Narrow 𝒜 𝔸.h} {I : Type} {U : Set G} {f : I → G → ℝ} {l : G → ℝ} (h : ∀ i, N.HasFree U (f i))
    (up : ∀ g ∈ U, ∀ n : ℕ, g + n • 𝔸.h ∈ U) {𝒰 : Ultrafilter I} {w : I → ℝ} (pos : ∀ i, 0 ≤ w i)
    (lim : ∀ g ∈ U, Tendsto (fun i => w i * f i g) 𝒰 (𝓝 (l g))) : N.HasFree U l := by
  choose R _ _ _ M mono h using h
  obtain ⟨S, _, a, _, Φ, _, _, len⟩ := FormsAsCovers.Near.Inverse.exists_values R 𝒰 fun i => (w i).toNNReal
  have := Φ.preservesFiniteLimits_of_preservesHomology; have := Φ.preservesFiniteColimits_of_preservesHomology
  refine ⟨S, _, a, ‹_›, (famMod M).map Φ, fun δ s m a => ?_,
    fun g m => ⟨?_, len _ _ ENNReal.ofReal_ne_top ((ENNReal.tendsto_ofReal (lim g m)).congr fun i => ?_)⟩⟩
  · have : Mono ((famMod M).act a (a + δ • 𝔸.h) s) := ⟨fun _ _ e => funext fun i => (mono i δ s m a).1 _ _ (congrFun e i)⟩
    exact Φ.map_mono _
  · simpa only [zero_smul, add_zero] using good_of_joint (M := famMod M) (Tests.Limit.ev R) (fun _ => funext) (fun i n => (h i _ (up g m n)).1) Φ 0
  · exact (ENNReal.ofReal_mul (pos i)).trans (congrArg _ (h i g m).2.symm)
end

open GaussianFoundations GaussianFoundations.Laurent
variable {P A : Type} [Ring A] {Y : Tests.Space P} {d : ℕ} (F : Filtration Y d A) (H : Y.Convex)

theorem factors : Factors (F.axes H).h (F.axes H) := by
  filter_upwards [Ioo_mem_nhdsGT (Nat.one_div_pos_of_nat (α := ℝ) (n := d))] with δ ⟨p, l⟩
  rw [lt_div_iff₀ d.cast_add_one_pos] at l
  obtain ⟨x, m, -, k⟩ := F.exists_params (g' := δ • Y.polar H) (Y.Convex.smul_mem p.le H.2)
  refine ⟨_, x, m, fun j => mem_span_of_koszul (N := fun n => F.deg H ((1 - δ * (d + 1)) • Y.polar H + n • δ • Y.polar H)) ?_
    (k _ (Y.Convex.smul_mem (sub_nonneg.2 l.le) H.2))⟩
  convert (F.axes H).mem j using 2
  change _ = Y.polar H; module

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
theorem exists_unit {U} : U ∈ T.space.Convex → ∃ s ∈ T.sec U, IsUnit s := fun ⟨Q, q⟩ => by
  have this (n : ℕ) : ∃ φ, ∀ v : Val (T.E n), v φ ≤ Q n v := let ⟨_, ⟨φ, m⟩, e⟩ := T.polytope q n; ⟨φ, fun v => e ▸ Finset.le_sup' v m⟩
  choose φ l using this
  exact ⟨fun n => (T.X n).unit (φ n), (Tower.mem_sec q).2 (.of_mem fun n => (T.X n).unit_mem (l n)), Pi.isUnit_iff.2 fun _ => AddChar.val_isUnit ..⟩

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
