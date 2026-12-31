import GaussianModel.FormsAsCovers.ShtukaSquare.ModuleRanks.GenericFibreSheaves
import GaussianModel.FormsAsCovers.ShtukaSquare.ModuleRanks.KernelFormula.Hypotheses
import GaussianModel.FormsAsCovers.ShtukaSquare.Smooth.ShtukaSquare

noncomputable section
set_option maxHeartbeats 800000
namespace FormsAsCovers.Blur.ModuleRanks.Setup
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Laurent Grand Filter Topology FormsAsCovers.Blur.True Diagonal
open QuaternionForms (Gauge consts)
open Grand.Variety (late ev od)
open scoped ENNReal NNReal
variable {L : Lin} [World L] [Arith L] {n : ℕ} [HasField n] [NeZero n] [NeZero (2 * frank n - 2)] (c : Setup L n) {Λ : Type} [Ring Λ]

structure Cell where
  {m : ℕ}
  𝓒 : Cells n c.𝔎 (c.ℒ m)
  {K : Image.Space₂ c.square.sec}
  (ρ κ : ℝ)
  C : ℚ
  ρ_pos : 0 < ρ
  C_pos : 0 < C
  sharp : c.square.IsSharp K (𝓒.set ⊥) ρ κ
  thin : c.square.HasThinLayers K (𝓒.set ⊥)
  small : ∃ C₀ ≤ (C : ℝ), 𝓒.IsSmall c.square C₀
  dense (g : c.𝔎) (l : c.ℒ m) : ∃ h, g⁻¹ * c.incl h ∈ 𝓒.cell l
  same (h : c.H) : (𝓒.label (c.incl h)).1 = c.ι h
  nonempty : 𝓒.E.Nonempty
  near : Subtype.val '' 𝓒.E ⊆ closure c.𝔾
  shrinks : Tendsto (fun l => 𝓒.label '' 𝓒.cell l) atTop (𝓝 1).smallSets

def small : Filter c.Cell := (𝓝 1).comap Cell.κ ⊓ (𝓝 1).smallSets.comap fun κ => κ.𝓒.set ⊥

theorem IsThick.neBot {c : Setup L n} (h : c.IsThick) : c.small.NeBot := inf_neBot_iff.2 fun _ ⟨_, x, i⟩ _ ⟨_, y, j⟩ => by
  obtain ⟨U, m, y⟩ := eventually_smallSets.1 y
  obtain ⟨κ, lt, x, pos⟩ := (Eventually.and x (eventually_gt_nhds one_pos)).exists_lt
  obtain ⟨K, generic, least, β, m', thin⟩ := true_layers c.Q c.mem c.monomials
  obtain ⟨β', m'', sharp⟩ := Square.exists_isSharp generic least (isPure c.Q c.mem) c.monomials ⟨pos, lt⟩
  obtain ⟨_, 𝓒, sub, ⟨W, w, wide⟩, dense, same, ne, near, shrinks, C, small⟩ := c.cells _ (inter_mem m (inter_mem m' m''))
  simp only [Set.subset_inter_iff] at sub
  obtain ⟨ρ, sharp⟩ := sharp _ sub.2.2
  obtain ⟨t, pt, μ, pμ, thick⟩ := h W w
  obtain ⟨C', lt⟩ := exists_rat_gt C
  exact ⟨⟨𝓒, ρ, κ, C', sharp.pos pos ⟨t, pt, μ, pμ, thick.mono fun _ l => l.trans (Square.length_mono wide le_rfl le_rfl)⟩, Rat.cast_pos.1 (small.nonneg.trans_lt lt), sharp,
    (thin _ sub.2.1).1, ⟨C, lt.le, small⟩, dense, same, ne, near, shrinks⟩, i x, j (y _ sub.1)⟩

structure Direct where
  {ν : ℝ}
  {τ : ℚ}
  {𝓢 : Graded (ℚ × ℚ) c.square.R}
  {Φ : ℚ × ℚ → ℚ × ℚ → c.square.R → c.R}
  is : IsDirect c.Q c.mem true ν τ 𝓢 Φ

def directs : Filter c.Direct := atTop.comap Direct.τ ⊓ c.square.graded.large.comap Direct.𝓢

abbrev fst : c.R →ₒ c.square.R := c.square.fst

abbrev move (g : c.𝔾) (e : ℚ) (N : SubquotientModule₂ ℚ c.R Λ) : SubquotientModule₂ ℚ c.R Λ := N.along (· - e) (c.act g)

abbrev out (s : {s : ℚ // 0 < s}) (T : ℚ) (X : SubquotientModule₂ (ℚ × ℚ) c.square.R Λ) : SubquotientModule₂ ℚ c.R Λ := (X.slice c.fst (T * s)).along (· * s.1) (c.flow s).inv

def IsLow (𝓡 : Graded ℚ c.R) (G : Gauge Λ) (w : ℚ) (N : SubquotientModule₂ ℚ c.R Λ) : Prop := ∃ 𝒢 m, (∀ g ∈ 𝒢, g ∈ Set.Icc 0 w) ∧ N.Thick 𝓡 G c.Y 𝒢 m

variable {c} (κ : c.Cell) (s : {s : ℚ // 0 < s}) (φ : c.Direct) {𝓡 𝓡₀ : Graded ℚ c.R} {G : Gauge Λ} {N : SubquotientModule₂ ℚ c.R Λ} {ρ : SubquotientModule₂ ℚ c.R Λ → ℝ≥0∞} {w w' T : ℚ}

abbrev Direct.box (N : SubquotientModule₂ ℚ c.R Λ) : SubquotientModule₂ (ℚ × ℚ) c.square.R Λ := ((c.flow s).turn N).box φ.Φ

abbrev Cell.eqs (l : c.ℒ κ.m) (i : Fin (κ.𝓒.index l)) : Set ((ℚ × ℚ) × c.square.R) := c.square.eqs φ.𝓢 (κ.𝓒.coset l i)

def Cell.total (ρ : SubquotientModule₂ ℚ c.R Λ → ℝ≥0∞) (T : ℚ) (N : SubquotientModule₂ ℚ c.R Λ) (l : c.ℒ κ.m) : ℝ≥0∞ := ∑ i, ρ (c.out s T ((φ.box s N).cut (κ.eqs φ l i)))

def Cell.rank : ℝ≥0 := (κ.ρ * φ.ν / c.square.vol).toNNReal

theorem Cell.isLabelled : Formula.IsLabelled c.Q c.mem κ.𝓒 c.ι ((frank n * frank n : ℕ) + 2) :=
  { dense := ⟨_, κ.dense, κ.same⟩, hom := c.uniform', pos := by positivity, small := κ.small.imp fun _ => And.right, settles := c.settles }

theorem directs_top (τ : ℚ) : ∀ᶠ φ in c.directs, τ ≤ φ.τ := mem_inf_of_left ((eventually_ge_atTop τ).comap _)

theorem directs_ring {p : _ → Prop} (h : ∀ᶠ 𝓢 in c.square.graded.large, p 𝓢) : ∀ᶠ φ in c.directs, p φ.𝓢 := mem_inf_of_right (h.comap _)

theorem fst_mem {a x} (m : x ∈ (sections c.R).sec a) : c.fst x ∈ c.square.graded.sec (a, 0) := by simpa [Square.graded] using! (c.Q.mem_sec₁ c.mem m).1

theorem snd_mem {a x} (m : x ∈ (sections c.R).sec a) : c.square.snd x ∈ c.square.graded.sec (0, a) := by simpa [Square.graded] using! (c.Q.mem_sec₁ c.mem m).2

variable (c) in
def scaled (𝓡 : Graded ℚ c.R) : Graded ℚ c.R := 𝓡.comap (.mulRight s.1⁻¹) (c.flow s).hom.toRingHom

theorem scaled_le (h : 𝓡 ≤ sections c.R) : c.scaled s 𝓡 ≤ sections c.R := fun _ _ m => (c.flow s).mem_rat.1 (h _ m)

theorem Direct.large : ∀ᶠ 𝓡 in (sections c.R).large, φ.𝓢.all.Countable → φ.𝓢.Maps 𝓡 Prod.snd φ.Φ := eventually_imp_distrib_left.2 fun h =>
  (eventually_countable_forall.2 fun a => eventually_countable_forall.2 fun b => (eventually_countable_ball (h.preimage (Prod.mk_right_injective (b - a)))).2
    fun _ m => Graded.eventually_mem (φ.is.mem_sec m)).mono fun _ h => ⟨φ.is.isRep, h _ _ _⟩

variable {s φ}

namespace IsLow

theorem toOver : c.IsLow 𝓡 G w N → N.Over 𝓡 | ⟨_, _, _, h⟩ => h.1

theorem mono (le : 𝓡₀ ≤ 𝓡) (l : w ≤ w') : c.IsLow 𝓡 G w N → c.IsLow 𝓡₀ G w' N | ⟨_, _, k, h⟩ => ⟨_, _, fun g m => ⟨(k g m).1, (k g m).2.trans l⟩, h.mono le⟩

theorem twist {e} (p : 0 ≤ e) (l : w + e ≤ w') : c.IsLow 𝓡 G w N → c.IsLow 𝓡 G w' (N.twist e)
  | ⟨_, _, k, h⟩ => ⟨_, _, Finset.forall_mem_image.2 fun g m => ⟨add_nonneg (k g m).1 p, by linarith [(k g m).2]⟩, h.twist e⟩

theorem turn (σ : Symmetry c.Y (2 * frank n - 2)) (le : 𝓡₀ ≤ sections c.R) (sub : σ.image 𝓡₀.all ⊆ 𝓡.all) (l : w * σ.c ≤ w') : c.IsLow 𝓡 G w N → c.IsLow 𝓡₀ G w' (σ.turn N)
  | ⟨_, _, k, h⟩ => ⟨_, _, Finset.forall_mem_image.2 fun g m => ⟨mul_nonneg (k g m).1 σ.pos.le, (mul_le_mul_of_nonneg_right (k g m).2 σ.pos.le).trans l⟩, σ.thick h le sub⟩

theorem flow (le : 𝓡 ≤ sections c.R) (l : w * s ≤ w') : c.IsLow 𝓡 G w N → c.IsLow (c.scaled s 𝓡) G w' ((c.flow s).turn N) :=
  turn _ (scaled_le s le) (Set.image_subset_iff.2 fun _ => id) l

end IsLow

theorem flow_act (s g x) : (c.flow s).hom (c.act g x) = c.act g ((c.flow s).hom x) := by
  obtain ⟨x, rfl⟩ := UltraPower.mk_surjective late x
  change UltraPower.map late _ _ = UltraPower.map late _ (UltraPower.map late _ _)
  simp only [UltraPower.map_mk]
  refine congrArg _ (funext fun _ => DFunLike.congr_fun (c.M.cone.ext (φ := (c.M.root s).comp (c.M.acts.hom g)) (ψ := (c.M.acts.hom g).comp (c.M.root s)) (fun a => ?_) fun v => ?_) _)
  · simp only [OpHom.comp_apply, c.M.hom_emb, c.M.root_emb]
    exact congrArg _ (Op.graph_inj.1 (by simp only [graph_ofFEmb]; exact (Sht.act_flow ..).symm))
  simp only [OpHom.comp_apply, c.M.hom_x, c.M.root_x]
  exact congrArg _ (Subtype.ext (smul_comm g.1 ((s.1⁻¹ : ℚ) : ℝ) _).symm)

theorem hom_Θ (s) (t : ℚ) : (c.flow s).hom (c.Θ (t * s : ℚ)) = c.Θ t := by simpa [Symmetry.right, mul_comm (t : ℝ)] using congrArg (c.flow s).hom (c.flow_Θ s 1 t).symm

end FormsAsCovers.Blur.ModuleRanks.Setup
