import GaussianModel.FormsAsCovers.Bounds.DominatedMixtures
import GaussianModel.FormsAsCovers.Bounds.FieldMixtures.Main

set_option backward.isDefEq.respectTransparency false

namespace FormsAsCovers.Bound.Linear
open CategoryTheory GaussianFoundations.Laurent Hall Filter Topology FormsAsCovers.Bound.Field
open RamanujanBound (len SemiLength)
open QuaternionForms (NRing)

variable {K 𝔄 𝔅 ι : Type} [OpField K] [NRing 𝔄] [NRing 𝔅] [Fintype ι] {C C' : Type*} [Category C] [Abelian C] [SemiLength C] [Category C'] [Abelian C']
  [SemiLength C'] {X : C} {X' : C'} {ρ : 𝔄 →+* End X} {ρ' : 𝔅 →+* End X'} {𝒰 : Ultrafilter (𝔄 × 𝔄)} {S : Set GaussianFoundations.Site} {c : ι → ℝ} {w : ι → 𝔄} {x a b : 𝔄}

variable (ρ c w) in
def Positive : Prop := ∀ ⦃𝒰⦄, IsEigen ρ 𝒰 → 0 ≤ ∑ k, c k * share ρ 𝒰 (ρ (w k))

variable (mix : IsMixture ρ)
include mix

theorem positive_of_parts (s : S.Countable) (o : ∀ k, Lies S (w k)) (h : ∀ x a, Lies Sᶜ x → Lies Sᶜ a → 0 ≤ ∑ k, c k * part ρ x a (ρ (w k))) :
    Positive ρ c w := fun 𝒰 e => by
  refine ge_of_tendsto (tendsto_finsetSum _ fun k _ => (tendsto_mean ρ 𝒰 (ρ (w k))).const_mul (c k)) ?_
  filter_upwards [e.dvd, e.le (eventually_off s)]
  rintro ⟨x, y⟩ ⟨a, rfl : y = x * a⟩ l
  obtain ⟨g, fix, oa⟩ := Lies.exists_copy l s (NRing.lies a)
  simp only [Prod.smul_mk, Prod.mk.injEq, smul_mul'] at fix
  obtain ⟨ox, -⟩ := lies_prod.1 l
  rw [← fix.2, fix.1]
  simp only [Field.mean, (mix.exactOff (o _)).rank_piece ox oa, ← mul_div_assoc, ← Finset.sum_div]
  exact div_nonneg (h _ _ ox oa) (RamanujanBound.rank_nonneg _)

theorem isMixture_comp {i : 𝔅 →+* 𝔄} (smul : ∀ (g : GaussianFoundations.Laurent.Sym) x, i (g • x) = g • i x) : IsMixture (ρ.comp i) :=
  have lies {S x} (o : Lies S x) : Lies S (i x) := o.of fun g e => by rw [← smul, e]
  have apart {x y : 𝔅} (d : x ⫫ y) : i x ⫫ i y := have ⟨_, _, p, q⟩ := d.exists_countable; (lies p).apart (lies q) disjoint_compl_left
  ⟨fun g x => (congrArg (fun x => size (ρ x)) (smul g x)).trans (mix.symm g (i x)), fun d => mix.right (apart d), fun d => mix.left (apart d)⟩

variable (W : Words K 𝔄)
include W

theorem exists_isField (e : IsEigen ρ 𝒰) : ∃ (R : Type) (_ : OpField R) (T : 𝔄 →+* R), FormsAsCovers.Bound.Field.IsField ρ 𝒰 T := by
  obtain ⟨D, _, _, _, Z, σ, _, same⟩ := FormsAsCovers.Bound.Field.exists_action (ρ := ρ) (ω := Empty.elim) e.le Set.countable_empty (·.elim)
  have sz (x) : size (σ x) = share ρ 𝒰 (ρ x) := by simpa using same 1 (.of (.inl x))
  have one : len Z = 1 := by simpa only [map_one, size_one, e.share_one] using sz 1
  obtain ⟨R, _, T, smul, norm, -⟩ := (e.isPure mix W sz).exists_field W
  exact ⟨R, _, T, e, smul, fun x => by rw [← sz, ← one_mul ‖T x‖, ← one]; exact (norm x).symm⟩

theorem Positive.total (h : Positive ρ c w) : 0 ≤ ∑ k, c k * size (ρ (w k)) := by
  obtain z | big := (RamanujanBound.len_nonneg X).eq_or_lt'
  · have (f : End X) : size f = 0 := ((RamanujanBound.rank_le_src _).trans z.le).antisymm (size_nonneg f)
    simp [this]
  obtain ⟨S, s, o⟩ := exists_lies w
  obtain ⟨𝒰, e, l⟩ := mix.exists_eigen W big s (fun k => mix.exactOff (o.apply k)) (-c ·)
  simp only [neg_mul, Finset.sum_neg_distrib] at l
  linarith [mul_nonneg big.le (h e)]

theorem Positive.mul (h : Positive ρ c w) (o : ∀ k, Lies S (w k)) (ox : Lies Sᶜ x) (oa : Lies Sᶜ a) :
    Positive ρ (Sum.elim c (-c ·)) (Sum.elim (x * w ·) (x * a * w ·)) := fun 𝒰 e => by
  obtain ⟨R, _, T, f⟩ := exists_isField mix W e
  have l : share ρ 𝒰 (ρ (x * a)) ≤ share ρ 𝒰 (ρ x) := by rw [← f.norm, ← f.norm, map_mul]; exact rank_mul_le_left ..
  refine (mul_nonneg (sub_nonneg.2 l) (h e)).trans_eq ?_
  rw [Fintype.sum_sum_type, ← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  dsimp only [Sum.elim_inl, Sum.elim_inr]
  rw [e.mul (ox.apart (o k) disjoint_compl_left), e.mul ((QuaternionForms.lies_mul ox oa).apart (o k) disjoint_compl_left)]; ring

variable (mix' : IsMixture ρ') (W' : Words K 𝔅) {i : 𝔅 →+* 𝔄} (smul : ∀ (g : GaussianFoundations.Laurent.Sym) x, i (g • x) = g • i x) {D : ℝ} (pos : 0 < D)
  (dom : ∀ x a, part ρ' x a 1 ≤ D * part ρ (i x) (i a) 1)
include mix' W' smul pos dom

theorem Positive.of_le {w : ι → 𝔅} (h : Positive ρ c (i ∘ w)) : Positive ρ' c w := by
  have lies {S x} (o : Lies S x) : Lies S (i x) := o.of fun g e => by rw [← smul, e]
  have sub := isMixture_comp mix smul
  have total {ι : Type} [Fintype ι] (c) (w : ι → 𝔅) (h : Positive ρ c (i ∘ w)) : 0 ≤ ∑ k, c k * size (ρ' (w k)) := by
    obtain ⟨S, s, o⟩ := exists_lies w
    refine mix'.sum_nonneg sub W' pos dom w c s o.apply fun x a ox oa => ?_
    simpa [-End.mul_def, part, mul_sub] using (h.mul mix W (fun k => lies (o.apply k)) (lies ox) (lies oa)).total mix W
  obtain ⟨S, s, o⟩ := exists_lies w
  refine positive_of_parts mix' s o.apply fun x a ox oa => ?_
  have := total (Sum.elim c (-c ·)) (Sum.elim (x * w ·) (x * a * w ·)) (by
    convert h.mul mix W (fun k => lies (o.apply k)) (lies ox) (lies oa) using 1
    ext (k | k) <;> simp)
  simpa [-End.mul_def, part, mul_sub] using this

end FormsAsCovers.Bound.Linear
