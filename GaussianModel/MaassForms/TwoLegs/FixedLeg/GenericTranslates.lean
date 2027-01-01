import GaussianModel.Foundations.Moduli.Regular.Jumps
import GaussianModel.MaassForms.RichFields.SiteRelations
import GaussianModel.MaassForms.RichFields.CauchyCriterion

noncomputable section
namespace Maass.Legs.Frozen
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Sheaf Filter Topology Rules
open GaussianFoundations.Fibres (corank sec)

variable {L Ω : Lin} [Tensor Ω] {Z : Flow} {ι κ : Type} [Finite ι] [Finite κ] {S : Set Site} {ε : ℝ}

def far (Z : Flow) : Filter Z := comap Z.pos atTop

instance : (far Z).NeBot := NeBot.comap_of_surj inferInstance fun t => ⟨_, Z.pos_real t⟩

theorem exists_off [Sited L] (c : S.Countable) (X : L.Sub ι) (Y : Ω.Sub κ) : ∃ g, On Sᶜ (perm g X) ∧ On Sᶜ (perm g Y) := by
  obtain ⟨A, a, x⟩ := exists_on X; obtain ⟨B, b, y⟩ := exists_on Y
  obtain ⟨g, d⟩ := Site.exists_disjoint (a.union b) c
  exact ⟨g, On.mono (On.image (On.inl x) g) d.subset_compl_left, On.mono (On.image (On.inr y) g) d.subset_compl_left⟩

variable [World L] [Sheaves L] [Places L] {c : Curve L Z} {X X' : L.Sub ι} {Y : Ω.Sub ι}

theorem values_of_low {A : L.Sub Unit} (a : c.Alg A) (b : Bdl A) (o : On c.σ.sitesᶜ A) (e : 0 < ε) :
    ∃ δ > 0, ∀ {α Y η}, IsProfile α → (∀ z, α z ≤ δ) → c.Alg Y → On c.σ.sitesᶜ Y → (∀ z, α z ≠ 0 → exc (c.tr z A) Y ≤ η) →
      ∀ k, exc (sec c.σ k A) (c.K k α ⊔ Y.pow _) ≤ (ε + η) * mass α := by
  refine (c.exists_drift_le a e).imp fun δ h => ⟨h.1, fun {α Y η} p low y o' near k => (c.exc_sections_le_of_drift_le a y b o o' p (fun z n => ?_) k).trans_eq' ?_⟩
  · grw [c.drift_le a (c.alg_tr _ y) a (c.alg_tr 1 a), h.2 1 (by simpa using h.1) _ (low z), c.tr_one, ← (c.tr z).exc_apply_apply a (c.alg_tr z⁻¹ y)]
    simpa using near z n.ne'
  rw [← excess_reindex (e := .prodPUnit _), reindex_sup]
  congr 2 <;> ext <;> simp [Function.comp_def]

theorem isProfile_indicator {U : Set Z} (m : MeasurableSet U) (b : Bornology.IsBounded U) (e : 0 < ε) : IsProfile (U.indicator fun _ => ε) :=
  ⟨Set.indicator_nonneg fun _ _ => e.le, (MeasureTheory.integrableOn_const b.measure_lt_top.ne).integrable_indicator m,
    .of_support_subset_isCompact b.isCompact_closure (Set.support_indicator_subset.trans subset_closure)⟩

theorem excess_pack (f : Frame c) {A : L.Sub Unit} {Q} (q : On f.Sᶜ Q) (o : On f.sitesᶜ A) (α) :
    f.k * exc (pack f.Φ Q) (f.K α ⊔ A) = exc Q (c.K f.k α ⊔ A.pow _) := by
  have i := f.indep (f.off (c.on_K f.k α)); have a := On.mono o f.sub_S; have j : Indep (A.pow (Fin f.k)) _ := f.indep (Class.pow _ a)
  nth_rw 1 [show A = pack f.Φ (A.pow _) by simp [f.packing.packs.pack_pow (f.indep a).symm]]
  rw [Frame.K, ← f.packing.packs.pack_sup i.base j.base, f.packing.excess_pack_eq_div_card (f.indep q) (i.sup_left j), Nat.card_fin, mul_div_cancel₀ _ f.pos.ne']

theorem enough {A : L.Sub Unit} (a : c.Alg A) (b : Bdl A) (o : On c.σ.sitesᶜ A) (e : 0 < ε) {δ : ℝ} (d : 0 < δ) :
    ∀ᶠ k in atTop, ∀ (x : c.Valued Ω) N, On c.σ.sites N → (rk A - ε) * corank N - δ ≤ exc (x (sec c.σ k A)) N := by
  filter_upwards [Fibres.enough (σ := c.σ) ⟨c.reg_of_alg a, b, o⟩ (lt_min e d)] with k h x N n
  refine le_trans ?_ ((h x _ N o n).trans_eq ?_)
  · gcongr; exacts [Fibres.corank_nonneg _, min_le_left .., min_le_right ..]
  · rw [sec, x.map_reindex _ (x.le (c.σ.const_Γ ..)), ← excess_reindex (e := .prodPUnit _)]; congr 1; ext; simp [Function.comp_def]

def translate (x : c.Valued Ω) (u : Z) : c.Valued Ω :=
  x.comp (.ofPEmb (c.tr u) x.le fun _ _ _ => c.tr_perm ..) (fun _ _ _ (h : c.C _) => by simpa [h] using h) fun _ _ _ => c.alg_tr u

@[simp] theorem translate_apply (x : c.Valued Ω) (u) : translate x u X = x (c.tr u X) := rfl

variable {x : c.Valued Ω} (free : ∀ u ∈ c.periods x, Z.pos u = 0)
include free

end Maass.Legs.Frozen
