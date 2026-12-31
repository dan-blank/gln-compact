import GaussianModel.FormsAsCovers.ShtukaSquare.ModuleRanks.FreeModulesThick
import GaussianModel.FormsAsCovers.ShtukaSquare.ModuleRanks.SideConditions
import GaussianModel.FormsAsCovers.ShtukaSquare.ModuleRanks.BoundaryRemoval
import GaussianModel.FormsAsCovers.ShtukaSquare.ModuleRanks.KernelFormula.LargeSubrings

noncomputable section
set_option maxHeartbeats 800000
namespace FormsAsCovers.Blur.ModuleRanks
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Laurent Grand Filter Topology FormsAsCovers.Blur.True Diagonal
open QuaternionForms (Gauge consts)
open Grand.Variety (late ev od)
open scoped ENNReal NNReal Pointwise
variable {L : Lin} [World L] [Arith L] {n : ℕ} [HasField n] [NeZero n] [NeZero (2 * frank n - 2)] (c : Setup L n)

namespace Setup

abbrev R : Type := c.M.X.Lim

abbrev Y : Space c.R := c.M.X.geometry.toSpace

abbrev Θ : AddChar ℝ c.R := HodgeSquare.theta c.M c.γ

abbrev act (g : c.𝔾) : c.R →ₒ c.R := UltraPower.map late (c.M.acts.hom g)

theorem isAuto (g : c.𝔾) : IsAuto (Op (ground c.𝓖).k.lin) (c.M.acts.hom g) := ⟨⟨.id _, c.M.acts.const g⟩, (c.M.acts.hom g⁻¹).toRingHom, .id _, c.M.acts.const _, fun _ =>
  (c.M.acts.mul ..).symm.trans (by rw [inv_mul_cancel, c.M.acts.one])⟩

def translation (g : c.𝔾) : Symmetry c.Y (2 * frank n - 2) := symmetry c.M.X (c.M.acts.above g (c.isAuto g)) (c.M.acts.above g⁻¹ (c.isAuto _)) (one_mul 1) fun _ =>
  (c.M.acts.mul ..).symm.trans (by rw [inv_mul_cancel, c.M.acts.one])

def flow (s : {s : ℚ // 0 < s}) : Symmetry c.Y (2 * frank n - 2) :=
  symmetry c.M.X (c.M.root_above s).2 (c.M.root_above ⟨_, inv_pos.2 s.2⟩).2 (inv_mul_cancel₀ s.2.ne') (HodgeSquare.root_cancel s)

@[simp] theorem flow_c (s) : (c.flow s).c = s := rfl

@[simp] theorem translation_c (g) : (c.translation g).c = 1 := rfl

theorem act_act (g h s) : c.act g (c.act h s) = c.act (g * h) s := by
  obtain ⟨s, rfl⟩ := UltraPower.mk_surjective late s; simp only [UltraPower.map_mk, c.M.acts.mul]

@[simp] theorem act_one (s) : c.act 1 s = s := by obtain ⟨s, rfl⟩ := UltraPower.mk_surjective late s; simp only [UltraPower.map_mk, c.M.acts.one]

theorem act_mem (g) {a s} : c.act g s ∈ (sections c.R).sec a ↔ s ∈ (sections c.R).sec a := by simpa using! (c.translation g).mem_rat (s := s) (a := a)

theorem Θ_mem {t : ℚ} (p : 0 ≤ t) : c.Θ t ∈ (sections c.R).sec t :=
  c.M.X.tower.scalar_mem ((approx_nonneg (t := fun _ : Unit => (t : ℝ)) fun _ => Rat.cast_nonneg.2 p).mono fun j p => (c.M.scalars (p ())).ge ⟨_, Set.smul_mem_smul_set (c.mem j), rfl⟩)

theorem Θ_scalar (t) : True.IsScalar (c.Θ t) := isScalar_mk (.of_forall fun _ => c.M.scalar _)

theorem flow_Θ (s g) (t : ℝ) : (c.flow s).inv (c.act g (c.Θ t)) = c.act g (c.Θ (s.1 * t)) := by
  change UltraPower.map late _ (UltraPower.map late _ (.mk late _)) = UltraPower.map late _ (.mk late _)
  simp only [UltraPower.map_mk, c.M.hom_x, c.M.root_x, inv_inv]
  refine congrArg _ (funext fun i => congrArg _ (Subtype.ext ?_))
  rw [show (fun _ : Unit => s.1 * t) = s.1 • fun _ => t from funext fun _ => (Rat.smul_def ..).symm, approx_smul, Pi.smul_apply, smul_assoc]
  exact (smul_comm g.1 (s.1 : ℝ) _).symm

structure Sheaf where
  {Λ : Type}
  [ring : Ring Λ]
  G : Gauge Λ
  {k : ℕ}
  P : Presentation c.R Λ k
  {ν : ℝ}
  {τ : ℚ}
  {𝓐 : Graded ℚ c.R}
  {π : ℚ → ℚ → c.R → consts c.R}
  model : IsModel c.M.X ν τ 𝓐 π
  const : ∀ s ∈ consts c.R, s ∈ 𝓐.sec 0
  mem (r i : Fin k) : od (P.q r i) ∈ 𝓐.sec (P.deg r)

attribute [instance] Sheaf.ring

namespace Sheaf
variable {c} (M : c.Sheaf)

abbrev N : SubquotientModule₂ ℚ c.R M.Λ := M.P.sheaf M.π

def 𝓡 : Graded ℚ c.R := M.𝓐.comap (.id _) ev

def size : ℝ≥0∞ := .ofReal M.ν * M.G (⊤ : Submodule M.Λ M.P.W) ⊥

def IsFine (Z : Set c.𝔾) (b : ℚ) (δ : ℝ) : Prop := (∀ r, M.P.deg r ∈ Set.Icc 0 b) ∧ ∃ g ∈ Z, M.P.IsFixed (.range c.Q.pair.fam) (c.act g <| c.Θ ·) δ

theorem le : M.𝓡 ≤ sections c.R := fun a s m => by
  obtain ⟨g, e⟩ := QuaternionForms.exists_move_eq TestsBoundedBy.even s
  exact Set.mem_of_eq_of_mem (eq_inv_smul_iff.2 e.symm) (Image.copy_mem g⁻¹ (M.model.le a m))

theorem needs : M.P.needs M.𝓡 ⊆ M.𝓐.all := Set.union_subset (Set.image_subset_iff.2 fun _ => id) (Set.range_subset_iff.2 fun _ => M.mem ..)

theorem thick (h : M.size ≠ ∞) : ∃ m, M.N.Thick M.𝓡 M.G c.Y {0} m := by
  have fin : M.G (⊤ : Submodule M.Λ M.P.W) ⊥ ≠ ∞ := fun e => h (by rw [size, e, ENNReal.mul_top (ENNReal.ofReal_pos.2 M.model.comes.pos).ne'])
  have free := (M.model.thick_free (G := M.G) M.P.const (ENNReal.coe_toNNReal (by finiteness)).ge).even M.le fun _ _ => id
  exact ⟨_, (congrArg (SubquotientModule₂.Thick ⟨M.P.W, _, ⊤, ·⟩ _ _ _ _ _) (bot_sup_eq _)).mp (free.quot (M.model.stable_relations M.P M.needs))⟩

abbrev turn (σ : Symmetry c.Y (2 * frank n - 2))
    (h : ∃ γ, ∃ h : IsAuto _ γ, c.M.X.tower.Above (c.M.X.tower.map h (inv_pos.2 σ.pos)) ∧ UltraPower.map late γ = σ.inv) : c.Sheaf where
  G := M.G
  P := σ.pull M.P
  ν := M.ν * (σ.c⁻¹ : ℚ) ^ (2 * frank n - 2)
  τ := M.τ / σ.c⁻¹
  𝓐 := M.𝓐.comap (.mulRight σ.c⁻¹) σ.hom.toRingHom
  π := σ.model M.π
  model := by
    obtain ⟨γ, _, above, e⟩ := h
    refine M.model.map (fun _ => above) fun a b s m => ⟨σ.hom s, by rwa [← mul_sub, mul_comm σ.c⁻¹], by rw [termwise_const, e, σ.left], ?_⟩
    rw [termwise_const, e, inv_mul_eq_div, inv_mul_eq_div]; rfl
  const s m := by simpa [Graded.comap] using! M.const _ (σ.const.2 m)
  mem r i := show σ.hom (od (σ.inv _)) ∈ M.𝓐.sec (σ.c * M.P.deg r * σ.c⁻¹) by
    rw [Variety.map_oddEmbedding, σ.right, mul_comm _ σ.c⁻¹, inv_mul_cancel_left₀ σ.pos.ne']; exact M.mem r i

abbrev flow (s : {s : ℚ // 0 < s}) : c.Sheaf := M.turn (c.flow s) ⟨_, _, (c.M.root_above ⟨_, inv_pos.2 s.2⟩).2, rfl⟩

abbrev cut {k : ℚ} (m : c.Θ k ∈ M.𝓡.sec k) : c.Sheaf :=
  ⟨M.G, M.P.cut (M.le _ m), M.model, M.const,
    Fin.cases (fun _ => Set.mem_of_eq_of_mem ((c.Θ_scalar k).odd_eq_self.trans (c.Θ_scalar k).ev_eq.symm) m) fun r => Fin.cases (by simp) (M.mem r)⟩

end Sheaf

def usual (Z : Set c.𝔾) (b : ℚ) : Filter c.Sheaf := (sections c.R).large.comap Sheaf.𝓡 ⊓ atTop.comap Sheaf.τ ⊓
  ⨆ (m : ℝ≥0) (k), (𝓝[>] 0).bind fun δ => 𝓟 {M | M.size ≤ m ∧ M.k = k ∧ M.IsFine Z b δ}

variable {c} {Z Z' : Set c.𝔾} {b b' : ℚ} {p : c.Sheaf → Prop}

theorem mapsTo_fam {γ : c.M.X.F →ₒ c.M.X.F} {ρ : Op (Sht (matrices L) n) → _} (h : ∀ a : Op (Sht (matrices L) n), γ (Variety.emb _ c.M.X.F a) = Variety.emb (Op (Sht (matrices L) n)) c.M.X.F (ρ a)) :
    Set.MapsTo (UltraPower.map late γ) (.range c.Q.pair.fam) (.range c.Q.pair.fam) := Set.forall_mem_range.2 fun a =>
  ⟨ρ a, .symm ((UltraPower.map_diag ..).trans (congrArg _ ((congrArg γ (c.Q.fixed_eq a)).trans ((h a).trans (c.Q.fixed_eq _).symm))))⟩

end Setup
end FormsAsCovers.Blur.ModuleRanks
