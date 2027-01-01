import ArtinConjecture.SolubleLayers.LinearMethod.Families.LimitFields.Sequences
import ArtinConjecture.SolubleLayers.LinearMethod.BoundaryVectors.SmoothFunctions
import ArtinConjecture.SolubleLayers.ZetaCocycles.AlgebraicCharacterExistence
noncomputable section
namespace ArtinSoluble.L.Fam.LimitFieldTwists
open Filter Topology
open Z (IsFieldSeq IsSetSeq los los_eventually_forall los_eventually_imp)
open Vec.Smooth (exists_pow_sub add_le)
variable {p : ℕ} [hp : Fact p.Prime] {L : LimitField p} {G : ℕ → Subgroup GQ} {S : Set (Place p)} {z : ℂ_[p]} {δ : ℝ}

theorem norm_pow_sub (h : ‖z - 1‖ ≤ δ) (k : ‖(p : ℂ_[p])‖ ≤ δ) (d1 : δ ≤ 1) (n : ℕ) : ‖z ^ p ^ n - 1‖ ≤ δ ^ n := by
  have d0 := (norm_nonneg _).trans h
  refine le_trans ?_ (pow_le_pow_of_le_one d0 d1 n.le_succ)
  induction n with
  | zero => simpa
  | succ n ih =>
    obtain ⟨r, hr, e⟩ := exists_pow_sub (b := 1) (ih.trans (pow_le_of_le_one d0 d1 (by simp))) (by simpa) d1 p
    rw [one_pow] at e
    rw [pow_succ, pow_mul, e, pow_succ']; exact norm_mul_le_of_le (add_le k hr) ih

theorem tendsto_pow (h : ‖z - 1‖ < 1) : Tendsto (fun n : ℕ => z ^ p ^ n) atTop (𝓝 1) :=
  have d := max_lt h (Z.norm_p_lt_one (p := p))
  tendsto_sub_nhds_zero_iff.1 (squeeze_zero_norm (norm_pow_sub le_sup_left le_sup_right d.le) (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) d))

theorem pow_eq_one (f : IsOfFinOrder z) (h : ‖z - 1‖ < 1) : ∀ᶠ n : ℕ in atTop, z ^ p ^ n = 1 :=
  roots_eq 1 (tendsto_pow h) tendsto_const_nhds f.orderOf_pos (.of_forall fun _ => by rw [pow_right_comm, pow_orderOf_eq_one]; simp)

theorem finite_torsion {C : Set ℂ_[p]} (c : IsCompact C) : {z ∈ C | IsOfFinOrder z}.Finite := by
  have p1 := Z.norm_p_lt_one (p := p)
  have key : ∀ (n : ℕ) (z : ℂ_[p]), z ^ p ^ n = 1 → ‖z - 1‖ < ‖(p : ℂ_[p])‖ → z = 1 := Nat.rec (by simp +contextual) fun n ih z e h => by
    obtain ⟨r, hr, k⟩ := exists_pow_sub (a := z) (b := 1) le_rfl (by simp) (h.trans p1).le p
    rw [one_pow] at k
    rw [ih (z ^ p) (by rwa [← pow_mul, ← pow_succ']) (k ▸ (norm_mul_le_of_le (add_le p1.le (hr.trans (h.trans p1).le)) le_rfl).trans_lt
      (by rwa [one_mul])), sub_self, zero_eq_mul, sub_eq_zero, add_eq_zero_iff_eq_neg] at k
    exact k.resolve_left fun e => h.not_ge (by rwa [e, norm_neg])
  obtain ⟨t, -, f, le⟩ := c.finite_cover_balls (e := ‖(p : ℂ_[p])‖) (norm_pos_iff.2 (Nat.cast_ne_zero.2 hp.out.ne_zero))
  refine (f.biUnion (t := fun x => {z ∈ Metric.ball x ‖(p : ℂ_[p])‖ | IsOfFinOrder z}) fun x _ => Set.Subsingleton.finite fun a ha b hb => ?_).subset
    fun z h => let ⟨x, m, k⟩ := Set.mem_iUnion₂.1 (le h.1); Set.mem_iUnion₂.2 ⟨x, m, k, h.2⟩
  have : ‖a / b - 1‖ < ‖(p : ℂ_[p])‖ := by
    rw [div_sub_one hb.2.isUnit.ne_zero, norm_div, hb.2.norm_eq_one, div_one, ← mem_ball_iff_norm, ← IsUltrametricDist.ball_eq_of_mem hb.1]; exact ha.1
  obtain ⟨n, e⟩ := (pow_eq_one (div_eq_mul_inv a b ▸ ha.2.mul (by simpa [isOfFinOrder_iff_pow_eq_one] using hb.2)) (this.trans p1)).exists
  exact eq_of_div_eq_one (key n _ e this)

theorem exists_cl (χ : L.toSubgroup →ₜ* ℂ_[p]ˣ) (h : ∀ g, ‖(χ g).1 - 1‖ < 1) (u : Z.UnrOut S χ) :
    ∃ ξ : Cl L.toSubgroup S →ₜ* ℂ_[p]ˣ, ∀ x, ξ (toCl _ S x) = χ x := BaseAux.descend _ (by exact QuotientGroup.mk_surjective) χ fun x hx => by
  have c : Continuous fun g => (χ g).1 - 1 := (Units.continuous_val.comp χ.continuous).sub continuous_const
  obtain ⟨a, -, ha⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty c.norm.continuousOn
  obtain ⟨δ, k, d1⟩ := exists_between (max_lt (h a) (Z.norm_p_lt_one (p := p)))
  rw [max_lt_iff] at k
  have d0 := (norm_nonneg _).trans_lt k.1
  refine Units.ext (eq_of_norm_sub_le_zero (ge_of_tendsto' (tendsto_pow_atTop_nhds_zero_of_lt_one d0.le d1) fun n => ?_))
  have n1 := fun g => Vec.Smooth.norm_unit (h g)
  let U : Subgroup L.toSubgroup := .ofDiv {g | ‖(χ g).1 - 1‖ ≤ δ ^ n} ⟨1, by simp [d0.le]⟩ fun a ha b hb => by
    simpa [← div_eq_mul_inv, div_sub_one, n1] using add_le ha ((norm_sub_rev _ _).trans_le hb)
  have le : χ.toMonoidHom.ker ≤ U := fun g (e : χ g = 1) => show ‖(χ g).1 - 1‖ ≤ δ ^ n by simp [e, d0.le]
  exact Subgroup.mem_sInf.1 ((QuotientGroup.eq_one_iff (N := clKer L.toSubgroup S) x).1 hx) U
    ⟨U.isOpen_of_mem_nhds ((c.norm.tendsto 1).eventually_le_const (u := δ ^ n) (by simp [d0])), (Abelianization.commutator_subset_ker _).trans le,
      ⟨n, fun g => show ‖(χ _).1 - 1‖ ≤ δ ^ n by simpa using norm_pow_sub (le_trans (ha (Set.mem_univ g)) k.1.le) k.2.le d1.le n⟩,
      fun w hw g hg => le (u w hw g hg)⟩

def hom {H : Subgroup GQ} {T} {α : GQ → ℂ_[p]} (h : Z.IsChar H T α) : H →ₜ* ℂ_[p]ˣ :=
  ⟨MonoidHom.toHomUnits ⟨⟨fun g => α g, h.one⟩, fun a b => h.mul a a.2 b b.2⟩,
    Units.continuous_iff.2 ⟨h.cont.restrict, Continuous.comp (g := fun g : H => α g) h.cont.restrict continuous_inv⟩⟩

variable {ω : ℕ → GQ → ℂ_[p]} {R : Set ℂ_[p]} (fin : R.Finite) (tor : ∀ z ∈ R, IsOfFinOrder z) (hG : IsFieldSeq L.toSubgroup G)
  (hS : IsPrimeSet L.toSubgroup S) (N : OpenSubgroup GQ)
  (h : ∀ᶠ m in NatHyperfilter, Z.IsChar (G m) .univ (ω m) ∧ ∀ g ∈ G m, ω m g ∈ R ∧ (g ∈ N → ‖ω m g - 1‖ < 1))
  (unr : ∀ v, Place.ofSeq p v ∉ S → ∀ᶠ m in NatHyperfilter, ∀ g ∈ G m, g ∈ (v m).I → ω m g = 1)
include fin tor hG hS h unr

end ArtinSoluble.L.Fam.LimitFieldTwists
