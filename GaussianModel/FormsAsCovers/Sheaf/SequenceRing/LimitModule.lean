import GaussianModel.FormsAsCovers.Sheaf.SequenceRing.Tower
import GaussianModel.FormsAsCovers.Sheaf.Roof.Defs
import GaussianModel.FormsAsCovers.Sheaf.Pigeonhole.Growth
import GaussianModel.AllRanks.Transport.LengthCategory
import GaussianModel.Ramanujan.LengthCategory.Ultraproduct
import GaussianModel.QuaternionForms.Length.GaugeConstruction

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace FormsAsCovers.Sheaf

open GaussianFoundations.Laurent Grand Function Filter Topology FormsAsCovers.Sheaf.Ring CategoryTheory Limits RamanujanBound
open Grand.Transport (modest inside)
open Grand.GradedComplexes (Rees)
open QuaternionForms (Rk Gauge)
open scoped ENNReal

namespace Tower

variable {I G : Type} [AddCommGroup G] [Module ℚ G] [DecidableEq G] (T : Tower I G)

abbrev term (i : I) : GrMod T.ring (ModuleCat.{0} (Grand.Variety.Values T.K)ᵐᵒᵖ) :=
  GradedComplexes.filtMod T.ring ((Pi.evalRingHom (fun i => (T.Y i).Lim) i).comp (Rees.val T.filt)) (fun a => (T.Y i).Γ (T.deg i a))
    fun a b _ h _ m => by simpa using Rees.val_mem h i _ _ m

abbrev gauge (i : I) : Gauge (Grand.Variety.Values T.K)ᵐᵒᵖ := ENNReal.ofReal (T.size i)⁻¹ • Rk

abbrev Spaces (i : I) := (modest (T.gauge i) (ℕ ⊕ (T.Y i).Amb)).FullSubcategory

omit [DecidableEq G] in
theorem size_eq (i) {M : Type} [AddCommGroup M] [Module (Grand.Variety.Values T.K)ᵐᵒᵖ M] (N : Submodule (Grand.Variety.Values T.K)ᵐᵒᵖ M) :
    Transport.size (T.gauge i) (.of _ N) = .ofReal (T.size i)⁻¹ * Rk N ⊥ := congrArg (ENNReal.ofReal (T.size i)⁻¹ * ·) (Rk.top_bot_subtype N)

abbrev spaces (i : I) : GrMod T.ring (T.Spaces i) := inside _ (T.term i) fun _ =>
  ⟨(T.size_eq i _).trans_ne (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (Rk_ne_top _ le_rfl _)), Cardinal.mk_le_of_injective (Sum.inr_injective.comp Subtype.val_injective)⟩

abbrev Γ : GrMod T.ring (BddFamily T.𝒰 T.Spaces) where
  obj a := ⟨fun i => (T.spaces i).obj a, isBdd_of_tendsto ((T.tends_vol a).2.congr fun i =>
    .trans (by simp [div_eq_inv_mul]) (congrArg ENNReal.toReal (T.size_eq i ((T.Y i).Γ (T.deg i a))).symm))⟩
  act a b := .mk' (fun x => BddFamily.homMk fun i => (T.spaces i).act a b x) fun _ _ => BddFamily.hom_ext fun i => map_add ((T.spaces i).act a b) ..
  act_of_ne m n := BddFamily.hom_ext fun i => (T.spaces i).act_of_ne m n
  act_one a := BddFamily.hom_ext fun i => (T.spaces i).act_one a
  act_mul c y m e := BddFamily.hom_ext fun i => (T.spaces i).act_mul c y m e

attribute [local instance] Abelian.hasFiniteBiproducts

variable {K E : Type} [OpField K] [Algebra ℚ K] [AddCommGroup E] [Module ℚ E] {d : ℕ} (Y : Grand.Variety K E d)

abbrev of (𝒰 : Ultrafilter I) (H : I → Val E → ℝ) (φ : I → E) (p : ∀ i, IsPolytope (H i)) (a : ∀ i, Ring.Absorbs Y (H i))
    (huge : Tendsto (fun i => Y.vol (H i) / Y.vol (H i + Toric.seg (φ i))) 𝒰 (𝓝 0)) : Tower I (ℚ × ℚ) where
  𝒰 := 𝒰
  K := K
  E _ := E
  d := d
  Y _ := Y
  deg i := .mk' (fun q => (q.1 : ℝ) • H i + (q.2 : ℝ) • Toric.seg (φ i)) fun _ _ => by simp only [Prod.fst_add, Prod.snd_add, Rat.cast_add]; module
  H := (1, 0)
  f := (0, 1)
  φ := φ
  deg_f := by simp
  polytope := by simpa
  absorbs := by simpa
  le q := (exists_nat_ge (max (q.1 : ℝ) q.2)).imp fun n l i => by
    simpa using add_le_add (smul_le_smul_of_nonneg_right (le_of_max_le_left l) (a i).nonneg) (smul_le_smul_of_nonneg_right (le_of_max_le_right l) (Toric.seg_nonneg (φ i)))
  huge := by simpa

end Tower

theorem Grows.compare {K E : Type} [OpField K] [AddCommGroup E] [Module ℚ E] {Y : Grand.Variety.Pads K E} {H Q : Val E → ℝ} {e} (h : Grows Y Q e) (ax : Y.Axioms)
    {c : ℕ} (pos : 0 < c) (le : H ≤ c • Q) (unit : ∀ δ > (0 : ℝ), ∃ u ∈ Y.𝒜 (δ • H - (δ / c) • Q), IsUnit u) : Grows Y H fun δ => c * e (δ / c) := fun δ p n => by
  obtain ⟨u, m, hu⟩ := unit δ p
  have l : δ / c ≤ δ := div_le_self p.le (mod_cast pos)
  filter_upwards [(h (δ / c) (by positivity) (n * c)).filter_mono (Y.sections_mono (a := n • H) (by rw [mul_smul]; gcongr))]
    with N ⟨μ, one, R, ⟨σ, y, hσ, small, all⟩, few⟩
  refine ⟨μ, one, Pigeon.raise (R.weaken l) (by linarith) (Nat.le_mul_of_pos_left _ pos), ⟨σ * u, y, hσ.mul hu, small.trans l, fun s k => ?_⟩,
    le_trans (Grand.Variety.excess_mono ?_ le_rfl le_rfl) (few.trans l)⟩
  · obtain ⟨b, i, dvd⟩ := all s k
    exact ⟨b * Grand.Variety.od u, by simpa using! Y.mul_mem i (ax.move_mem GaussianFoundations.TestsBoundedBy.odd m), by simpa [sub_mul, mul_assoc] using dvd.mul_right (Grand.Variety.od u)⟩
  · have := one_add_mul_le_pow (a := (n + 1 : ℝ)) (by linarith) c
    have c1 : (1 : ℝ) ≤ c := mod_cast pos
    rw [pow_mul]; gcongr
    rw [show (n + 2 : ℝ) = 1 + (n + 1) by ring]; push_cast; linarith

end FormsAsCovers.Sheaf
