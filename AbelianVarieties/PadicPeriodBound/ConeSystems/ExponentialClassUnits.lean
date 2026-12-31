import AbelianVarieties.PadicPeriodBound.ConeSystems.IndexEmbeddings
import AbelianVarieties.PadicPeriodBound.HeightLimitLattices.UniformVariables.Calculus
import AbelianVarieties.PadicPeriodBound.HeightLimitLattices.UniformVariables.Laws
import AbelianVarieties.PadicPeriodBound.HeightLimitLattices.LawsAtPrimes.LimitLaws
import AbelianVarieties.PadicPeriodBound.HeightLimitLattices.LawsAtPrimes.NearUniformTestFunctions

open Filter Topology Matrix Fintype NumberField
open scoped NNReal Kronecker
noncomputable section
namespace PeriodBoundConeSystems
open AbcFoundations HCone HeightLimitLattices
open PeriodBoundJetGap (Fld)
open MumfordTateTateForms.N
variable {b : Base} {ι κ : ExponentialSizeIndexSets b}

namespace Lt
variable {Λ : Lt b} {R R' : Type} [Fintype R] [Fintype R'] {Z Z' : Λ.LetterFamily R}
theorem t_top (Λ : Lt b) : Tendsto Λ.t b.U atTop := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp Λ.N_top)
theorem sc_le {t x y C : ℝ} (ht : 0 < t) (h : x ≤ 2 * √y) (h' : y ≤ C * t) : ((NNReal.sqrt t.toNNReal)⁻¹ : ℝ≥0) * x ≤ 2 * √C := by
  have := Real.sqrt_le_sqrt ((div_le_iff₀ ht).2 h')
  rw [Real.sqrt_div' _ ht.le, div_eq_inv_mul] at this
  rw [NNReal.coe_inv, Real.coe_sqrt, Real.coe_toNNReal _ ht.le]
  have := mul_le_mul_of_nonneg_left h (inv_nonneg.2 (Real.sqrt_nonneg t))
  linarith
theorem Uni.congr (h : Uni Z) (e : ∀ᶠ j in (b.U : Filter ℕ), Z j = Z' j) : Uni Z' := by
  filter_upwards [h, e] with j h e using e ▸ h
theorem Uni.mv (h : Uni Z) (g : Λ.LetterPermutations) : Uni (mv g Z) := h.mono fun j a => a.precomp (g j).symm.bijective
theorem unif_mulVec {N : ℕ} [NeZero N] [DecidableEq R] {a : Matrix R' R (ZMod N)} (h : Function.Surjective a.mulVec) :
    Unif a.mulVec := by
  classical
  exact IsNearUniform.unif (Ba.testNearUniform_of_surjective_hom a.mulVecLin.toAddMonoidHom h).nu
theorem Uni.lin (h : Uni Z) {a : ∀ j, Matrix R' R (ZMod (Λ.N j))} (s : ∀ᶠ j in (b.U : Filter ℕ), Function.Surjective (a j).mulVec) :
    Uni (lin a Z) := by
  classical
  filter_upwards [h, s] with j h s using h.comp (unif_mulVec s)
def SmU (Λ : Lt b) {P : ℕ → Type} (Y : ∀ j, P j → Setoid (Λ.Ω j)) : Prop :=
  ∃ C : ℝ, ∀ᶠ j in (b.U : Filter ℕ), ∀ p, ∃ m : ℕ, Real.log m ≤ C * Λ.t j ∧ Det m ⊤ (Y j p)
theorem SmU.nrm {F : ℕ → Type} [∀ j, Field (F j)] (W : ∀ j, LeveledPartitionPartyModel (F j)) {P : ℕ → Type} {Y : ∀ j, P j → Setoid (Λ.Ω j)}
    (h : Λ.SmU Y) : ∃ C : ℝ, ∀ᶠ j in (b.U : Filter ℕ), ∀ p, nrm (Λ.fil (W j) j (Y j p)) ≤ C := by
  obtain ⟨C, h⟩ := h
  refine ⟨2 * √C, ?_⟩
  filter_upwards [h, Λ.t_top.eventually_gt_atTop 0] with j h t p
  obtain ⟨m, a, d⟩ := h p
  rw [fil, nrm_smul]
  exact sc_le t (Ba.nrm_le (uniform_variable_laws.2.1 _ _ _ _ _) d) a
theorem SmU.par {A : Arith} {P : ℕ → Type} {Y : ∀ j, P j → Setoid (Λ.Ω j)} (h : Λ.SmU Y) :
    Par b fun j p => Λ.fil A.toLeveledPartitionPartyModel j (Y j p) := (h.nrm fun _ => A.toLeveledPartitionPartyModel).imp fun _ h => h.mono fun _ h p => ⟨⟨_, _, (uniform_variable_laws.2.1 _ _ _ _ A.toLeveledPartitionPartyModel).plus _, rfl⟩, h p⟩
theorem SmU.tight {F : ℕ → Type} [∀ j, Field (F j)] (W : ∀ j, LeveledPartitionPartyModel (F j)) {Y : ∀ j, ι.ι j → Setoid (Λ.Ω j)} (h : Λ.SmU Y) :
    Tight W fun j a => Λ.fil (W j) j (Y j a) := fun ε hε => by
  obtain ⟨C, h⟩ := h.nrm W
  obtain ⟨a, ha⟩ := uniform_variable_laws.2.2 C ε hε
  exact ⟨a, h.mono fun j h p => ha _ _ _ _ ((uniform_variable_laws.2.1 _ _ _ _ (W j)).plus _) (h p)⟩
end Lt
variable {A : Arith} {F : Fld} {Λ : Lt b} {Y : Λ.Var}
namespace Cx
variable {n l d : ℕ} {Δ : Seeded n} {D : Datum Δ l d} (c : Cx A D)
instance (F) : CountableInterFilter (c.most F) := by unfold most; infer_instance
theorem H₀_top : Tendsto c.b.H₀ c.b.U atTop := by
  refine tendsto_atTop_mono' _ ?_ c.Λ.t_top
  filter_upwards [c.J_le] with j h
  have a : (1 : ℝ) ≤ c.τ j := by exact_mod_cast (c.τ_le j).2.2
  exact le_trans (le_mul_of_one_le_left (Real.log_natCast_nonneg _) (one_le_pow₀ a)) h.1
variable {c} {p q : ExponentialSizeIndexSets c.b → Prop}
theorem ForAllLargeIndexSets.mono (h : c.ForAllLargeIndexSets p) (l : ∀ ι, p ι → q ι) : c.ForAllLargeIndexSets q := h.imp fun _ h ι a => l ι (h ι a)
theorem ForAllLargeIndexSets.and (h : c.ForAllLargeIndexSets p) (h' : c.ForAllLargeIndexSets q) : c.ForAllLargeIndexSets fun ι => p ι ∧ q ι := by
  obtain ⟨ι, h⟩ := h
  obtain ⟨κ, h'⟩ := h'
  refine ⟨ι.mul κ, fun μ a => ⟨h μ (a.of_le (.of_forall fun j => ⟨by positivity, ?_⟩)), h' μ (a.of_le (.of_forall fun j => ⟨by positivity, ?_⟩))⟩⟩
  · exact_mod_cast (Nat.le_mul_of_pos_right _ card_pos).trans_eq (card_prod _ _).symm
  · exact_mod_cast (Nat.le_mul_of_pos_left _ card_pos).trans_eq (card_prod _ _).symm
theorem exists_index_card_mul_exp_le (ι : ExponentialSizeIndexSets c.b) : ∃ κ : ExponentialSizeIndexSets c.b, ∀ j, card (ι.ι j) * Real.exp (c.b.H₀ j) ≤ card (κ.ι j) := by
  refine ⟨ι.mul { ι := fun j => Fin (⌊Real.exp (c.b.H₀ j)⌋₊ + 1), small := ⟨2, .of_forall fun j => ?_⟩ }, fun j => ?_⟩
  · have := c.b.ge j
    have a := Nat.floor_le (Real.exp_pos (c.b.H₀ j)).le
    have := Real.add_one_le_exp (c.b.H₀ j)
    rw [Real.log_le_iff_le_exp (by exact_mod_cast card_pos), two_mul, Real.exp_add, card_fin]
    push_cast; nlinarith
  · rw [card_prod, card_fin]; push_cast
    exact mul_le_mul_of_nonneg_left (Nat.lt_floor_add_one _).le (by positivity)
theorem ForAllLargeIndexSets.exists (h : c.ForAllLargeIndexSets p) : ∃ ι, p ι := by
  obtain ⟨ι, h⟩ := h
  obtain ⟨κ, k⟩ := exists_index_card_mul_exp_le ι
  refine ⟨κ, h κ (squeeze_zero (fun j => by positivity) (fun j => ?_) (Real.tendsto_exp_atTop.comp c.H₀_top).inv_tendsto_atTop)⟩
  rw [div_le_iff₀ (by exact_mod_cast card_pos), Pi.inv_apply, Function.comp_apply, le_inv_mul_iff₀' (Real.exp_pos _)]
  exact k j
theorem Car.emb {ι κ : ExponentialSizeIndexSets c.b} {T rd rd'} (V : Car ι T rd) (E : Emb ι κ) (h : ∀ Z, Lt.Uni Z → rd' Z = c.W₀.S.emb E (rd Z))
    (u : ∀ j s s', IsUnit (T.θ j s s')) :
    ∃ V' : Car κ T rd', (∀ Z, V'.y₂ Z = c.W.S.emb E (V.y₂ Z)) ∧ ∀ Z, V'.y Z = c.W.S.emb E (V.y Z) := by
  have on : ∀ y : c.Λ.LetterFamily T.R → _, c.W.S.PointsFollowRenamings (c.W.K c.S.et ι) y → c.W.S.PointsFollowRenamings (c.W.K c.S.et κ) fun Z => c.W.S.emb E (y Z) := fun y o =>
    ⟨fun Z h => c.W.emb_mem E c.S.bud (o.mem Z h), fun g Z h => by rw [Sys.rename_embedding, o.ren g Z h], fun Z Z' h => by rw [o.congr Z Z' h]⟩
  refine ⟨⟨_, _, on _ V.on₂, on _ V.on, fun Z hZ => ?_, V.fin.mono fun v a Z hZ => ?_⟩, fun _ => rfl, fun _ => rfl⟩
  · have e : (fun p => rd' (T.gal p Z)) = fun p => c.W₀.S.emb E (rd (T.gal p Z)) := funext fun p =>
      h _ (hZ.lin (.of_forall fun j => mulVec_surjective_iff_exists_right_inverse.2 (u j _ _).exists_right_inv))
    have k := c.LocalConeData.emb_fam E (V.inf Z hZ).1
    rw [e, ← k.2, ← (V.inf Z hZ).2, Look.emb_red]
    exact ⟨k.1, rfl⟩
  · rw [GlobalLocalConeSystem.red_emb, GlobalLocalConeSystem.red_emb, a Z hZ]
end Cx

end PeriodBoundConeSystems
