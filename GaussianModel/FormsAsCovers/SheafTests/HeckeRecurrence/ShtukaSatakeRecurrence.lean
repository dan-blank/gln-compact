import GaussianModel.FormsAsCovers.SheafTests.HeckeRecurrence.CuspDecayRecurrence
import GaussianModel.FormsAsCovers.SheafTests.HeckeRecurrence.SpecialFibreBand
import GaussianModel.FormsAsCovers.SheafTests.HeckeRecurrence.FormalSheafVanishing
import GaussianModel.FormsAsCovers.SheafTests.GlobalAtlas.BandTests
import GaussianModel.FormsAsCovers.ShtukaGraph.Defs
import GaussianModel.FormsAsCovers.SheafTests.HeckeRecurrence.SpecialFibreAngles
import GaussianModel.FormsAsCovers.ShtukaGraph.PairFibres
import GaussianModel.FormsAsCovers.ShtukaGraph.Bands.GraphOrders

noncomputable section
namespace FormsAsCovers.Tests.Hecke.Good
open Grand Global NumberField IsDedekindDomain Filter Space Cusp Real Sheaves
open Grand.Limit (Divisors)
open FormsAsCovers.Graph (Pair graph band step)
variable {n N : ℕ} {P : Type} [Divisors P] {Ω : Set P} [HasField n] (G : Good n N)

theorem log_mk : log (FinitePlace.mk G.v G.b.1) = -step G.v := by
  rw [G.eq, FinitePlace.mk_apply, FinitePlace.norm_embedding_int, G.v.intValuation_singleton (fun z => G.b.ne_zero (by simp [G.eq, z])) G.gen]
  rw [WithZeroMulInt.toNNReal_neg_apply _ WithZero.exp_ne_zero]
  simp [step, WithZero.toAdd_unzero_eq_log]

theorem le_step : 0.69 ≤ step G.v :=
  le_trans (by linarith [log_two_gt_d9]) (log_le_log two_pos (mod_cast NumberField.HeightOneSpectrum.one_lt_absNorm G.v))

theorem exists_good [IsPrincipalIdealRing (𝓞 (Fld n))] {v : HeightOneSpectrum (𝓞 (Fld n))} {p : ℕ} (pp : p.Prime) (m : ↑p ∈ v.asIdeal) (o : ¬p ∣ N) :
    ∃ G : Good n N, G.v = v := by
  obtain ⟨ϖ, e⟩ := (IsPrincipalIdealRing.principal v.asIdeal).1
  exact ⟨⟨v, ϖ, .mk0 ϖ (by simpa [e] using v.ne_bot), p, e, rfl, pp, m, o⟩, rfl⟩

set_option linter.unusedSectionVars false
variable [IsPrincipalIdealRing (𝓞 (Fld n))] [NeZero n] [FormsAsCovers.Graph.IsGauss (Fld n)] [Subsingleton (InfinitePlace (Fld n))] {x : P → Pair n}

local notation "𝐙" => G.Z Ω fun p => Pair.chain (x p)
local notation "𝐙'" => G.Z' Ω fun p => Pair.chain (x p)
local notation "𝐒" => G.S Ω fun p => Pair.chain (x p)

variable (h : Places Ω (fun p => (x p).chain) fun p => graph (x p).det)

variable (Ω x) in
def linked (σ : ℝ) : Ω → ℝ := fun p => band (x p).det (link (step G.v) σ)

include h

theorem orders (p : Ω) : (x p).det.zFin G.v * step G.v = 𝐙 p ∧ (x p).det.fieldMirror.zFin G.v * step G.v = 𝐙' p := by
  have k (c : Chain (Graph.base n)) (f : c.IsFixed) (s : c.z = 0) : c.zFin G.v * step G.v = c.fieldAnomaly G.b := by
    rw [f.fieldAnomaly_of_sharp s]
    obtain e | e := eq_or_ne G.v c.prime
    · rw [← e]; erw [G.log_mk]; ring
    have : FinitePlace.mk c.prime G.b.1 = 1 := G.eq ▸ (FinitePlace.norm_eq_one_iff_notMem _ c.prime G.ϖ).2 fun m =>
      e (HeightOneSpectrum.ext (G.v.isMaximal.eq_of_le c.prime.isPrime.ne_top (G.gen.trans_le ((Ideal.span_singleton_le_iff_mem _).2 m))))
    erw [c.zFin_of_ne e, this]; simp
  refine ⟨(k _ (x p).det_fixed ((Graph.z_eq_of_fieldAnomaly (x p).first).trans (h.sharp p))).trans ((x p).first _), ?_⟩
  have f := (x p).det_fixed.isFixed_fieldMirror
  rw [Z', ← (x p).second]
  generalize (x p).det.fieldMirror = c at f
  obtain z | z := c.z_nonneg.eq_or_lt
  · rw [← k c f z.symm, max_eq_left (mul_nonneg (c.zFin_nonneg _) (by linarith [G.le_step]))]
  have : 0 ≤ log (c.place G.b.1) := log_nonneg <| G.eq ▸
    InfinitePlace.one_le_of_lt_one (K := Fld n) (fun z => G.b.ne_zero (by simp [G.eq, z])) fun _ ne => (ne (Subsingleton.elim ..)).elim
  rw [f.fieldAnomaly_eq, c.zFin_of_z_pos z, c.zFin_of_z_pos z, zero_mul, max_eq_right (by simpa using mul_nonneg z.le this)]

theorem hasAngles : ∀ᶠ T in (space Ω).rich, ∀ {A B S : Type} [AddCommGroup A] [DecidableEq A] [Module ℝ A] [Ring B] [SetLike S B] [AddSubgroupClass S B]
    {𝒜 : A → S} [GradedRing 𝒜] {r n₀ : ℕ} [NeZero r] {𝔹 : RamanujanBound.Axes 𝒜 r} (K : Cox 𝔹 Ω) (reg : RegularFrom 𝔹 n₀) (R : Type) [Ring R] [Algebra ℚ R] [RamanujanBound.BigLength R],
    T = K.sheaves reg R → T.HasAngles 𝐒 := by
  obtain ⟨⟨a, b⟩, u, e, c, d⟩ := G.flat h
  have k {u} (a : u ∈ (space Ω).Convex) (b : -u ∈ (space Ω).Convex) :=
    (eventually_nef b).and ((eventually_nef ((space Ω).sup_mem b (zero_mem _))).and (eventually_nef a))
  filter_upwards [k a b, k c d, eventually_div (G.div h)] with T a b d
  rw [Good.S, e, ← sup_eq_left.2 (G.nonneg h).1] at d ⊢
  rintro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ K reg R _ _ _ rfl
  exact Cox.IsLeg.hasAngles a b d

theorem progression {p : Ω} (s : 0 < 𝐒 p) : Graph.IsProgression (graph (x p).det) (step G.v) (𝐙 p) (𝐙' p) := by
  replace s := lt_inf_iff.1 s
  have l : 0 ≤ step G.v := by linarith [G.le_step]
  rw [← (G.orders h p).1, ← (G.orders h p).2] at s ⊢
  exact Graph.isProgression (x p).det_fixed (pos_of_mul_pos_left s.1 l) (pos_of_mul_pos_left s.2 l)

theorem fibre [NeZero N] : IsFibre N (fun p => (x p).chain) (fun p => graph (x p).det) 𝐒 := G.isFibre h fun p _ pos =>
  (lt_or_ge 0 (𝐒 p)).elim (fun s => (G.progression h s).le pos.ne') fun s =>
    (min_le_iff.2 ((inf_le_iff.1 s).imp_right (mul_nonpos_of_nonneg_of_nonpos (exp_nonneg _)))).trans pos.le

theorem linked_under (σ) : Under (fun p => graph (x p).det) 𝐒 (G.linked Ω x σ) σ := (eventually_ge_atTop (exp (σ + 1))).mono fun _ l _ _ s near pos =>
  (tsum_link_le G.le_step (G.progression h s) near pos).trans (mul_le_mul_of_nonneg_right l pos.le)

theorem linked_eq {σ p} (l : 𝐙' p < exp (σ - step G.v / 2) * 𝐙 p) : G.linked Ω x σ p = 𝐙' p := by
  have pos := pos_of_mul_pos_right (((G.nonneg h).2 p).trans_lt l) (exp_nonneg _)
  obtain z | z := ((G.nonneg h).2 p).lt_or_eq
  · exact tsum_link_eq G.le_step (G.progression h (lt_min pos z)) pos.le l
  suffices ∀ s, graph (x p).det s = 0 by simp [linked, band, this, ← z]
  have a := left_ne_zero_of_mul ((G.orders h p).1.trans_ne pos.ne')
  refine fun s => by_contra fun o => (Graph.graph_cases (x p).det_fixed o).elim (fun ⟨v, b, c⟩ => ?_) fun k => a (k.1 _).1
  obtain rfl : v = G.v := (of_not_not (mt (Chain.zFin_of_ne _) b.ne')).trans (of_not_not (mt (Chain.zFin_of_ne _) a)).symm
  exact (mul_pos c (show 0 < step G.v by linarith [G.le_step])).ne' ((G.orders h p).2.trans z.symm)

variable (dets : Graph.IsChains fun p => (x p).det)
include dets

theorem linked_div (σ) : G.linked Ω x σ ∈ (space Ω).Div :=
  (band_mem_div dets (fun p m => .inl ((Graph.z_eq_of_fieldAnomaly (x p).first).trans (h.sharp ⟨p, m⟩))) contDiff_link (hasCompactSupport_link G.le_step)).1

variable [NeZero N] (K : Charts Ω (fun p => (x p).chain) (fun p => graph (x p).det) N) {σ : ℝ}

end FormsAsCovers.Tests.Hecke.Good
