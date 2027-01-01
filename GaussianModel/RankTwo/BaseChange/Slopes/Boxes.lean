import GaussianModel.RankTwo.BaseChange.Slopes.AuxiliarySystemsOfHeight
import GaussianModel.MaassForms.Variety.StableHull.Existence
import GaussianModel.MaassForms.Variety.Cut.Degree
import GaussianModel.MaassForms.Variety.Cut.PoissonTaylor

noncomputable section
namespace RankTwoForms.Slopes
open GaussianFoundations GaussianFoundations.Galois Maass Maass.Varieties Lin.Sub Filter Topology

variable {Ω : Lin} [Tensor Ω] {k F : SubField Ω} {x ε η Λ : ℝ}

structure Fine (h : Height k F) (x : ℝ) (s : Finset (Ω.Sub Unit)) (R : Set Site) (η : ℝ) (P : Pad Ω) : Prop where
  mem : F P.A
  off : On Rᶜ P.A
  even : IsEven ⊤ (h.emb P.A) x η η
  full : x - η ≤ P.cost k x (⊥ : Ω.Sub Unit)
  flat : ∀ Y ∈ s, F Y → rk Y < 1 → ∃ V D, V.Over k F ∧ 0 < D ∧ h.Even V D η η ∧ Flat k (sys ⊤ Y * sys ⊤ P.A * V) (P.κ * D) η

variable [Complete Ω]

theorem exists_fine {h : Height k F} (r : k.Rich) {p : Pad Ω → Prop} (e : ∀ᶠ P in good h x, p P) :
    ∃ s R η, R.Countable ∧ 0 < η ∧ ∀ P, Fine h x s R η P → p P := by
  let l := atTop.bind fun s => Site.large.bind fun R => (𝓝[>] 0).bind fun η => 𝓟 {P | Fine h x s R η P}
  have ev {p : Pad Ω → Prop} : (∀ᶠ P in l, p P) ↔ ∀ᶠ s in atTop, ∀ᶠ R in Site.large, ∀ᶠ η in 𝓝[>] 0, ∀ P, Fine h x s R η P → p P := .rfl
  suffices f : IsFrame h x l by
    obtain ⟨s, e⟩ := (ev.1 (e.filter_mono (le_sSup f))).exists
    obtain ⟨R, c, e⟩ := Site.exists_large e
    obtain ⟨η, e⟩ := exists_small e
    exact ⟨s, R, η, c, e⟩
  refine ⟨ev.2 (.of_forall fun _ => .of_forall fun _ => .of_forall fun _ _ f => f.mem),
    fun c => ev.2 (.of_forall fun _ => (Site.eventually_subset c).mono fun _ l => .of_forall fun _ _ f => On.mono f.off (compl_le_compl l)),
    fun {η} e => ev.2 (.of_forall fun _ => .of_forall fun _ => (small (ε := η) id).mono fun _ l P f => ?_),
    fun {η} e => ev.2 (.of_forall fun _ => .of_forall fun _ => (small (ε := η) id).mono fun _ l _ f => (sub_le_sub_left l _).trans f.full),
    fun {Y ν γ} y ν0 g g1 => ev.2 ?_⟩
  · exact (even_top h f.mem).1 (((even_top h f.mem).2 f.even).mono l l)
  filter_upwards [eventually_finset_mem_atTop Y] with s m
  filter_upwards [eventually_on Y] with R o
  filter_upwards [small (ε := γ ^ 3 / 2 * ν) id, small (ε := γ ^ 3 / 2) id, small (ε := γ * (γ / 2)) id] with η e₁ e₂ e₃ P f
  have κ0 := P.κ_pos
  obtain z | z := (exc_nonneg ⊤ (Y ⊔ P.A)).eq_or_lt
  · intro S B s _ b _
    rw [unnormalisedHull_eq_zero s (by positivity) (le_top.trans (excess_eq_zero₂.1 z.symm)), ← z]
    have := ht_nonneg b; have := exc_nonneg (h.emb S) B; have := exc_nonneg B (h.emb (Y ⊔ P.A))
    positivity
  obtain ⟨V, D, v, D0, e, fl⟩ := f.flat Y m y ((rk_mono le_sup_left).trans_lt (by simpa using z))
  rw [sys_mul (Class.top _) o (Class.top _) f.off, inf_idem] at fl
  exact castelnuovo r (Sys.over_sys.2 ⟨k.top, Class.sup _ y f.mem, z⟩) v g g1 ν0 κ0 D0 (e.mono e₁ e₂) (fl.mono (by positivity) e₃)

omit [Complete Ω] in
theorem Pad.cost_auxiliarySystem_value_eq_corank_mul_hull (P : Pad Ω) {Y : Ω.Sub Unit} (i : Indep Y P.A) (l : 0 ≤ Λ) :
    P.cost k Λ Y = (1 - rk Y) * ((sys ⊤ Y * sys ⊤ P.A).hull k (Λ * P.κ) / P.κ) := by
  obtain ⟨S, y, a⟩ := i
  have := Sys.rank_mul_hull (X := sys ⊤ Y * sys ⊤ P.A) (Sys.source_mem_mul (k := k) (by simp) (by simp)) (mul_nonneg l P.κ_pos.le)
  conv_rhs at this => rw [sys_mul (Class.top _) y (Class.top _) a, inf_idem, Sys.raw_sys_eq_unnormalisedHull]
  have p := P.r_pos
  simp only [Pad.cost, pow_unit, ← this, Sys.rank_mul, Sys.rank_sys, excess_top_unit, Pad.r] at p ⊢
  field_simp

variable (V : Variety Ω (Fin 2)) (i : Fin 2)

end RankTwoForms.Slopes
