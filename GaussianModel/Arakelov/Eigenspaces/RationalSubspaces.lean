import GaussianModel.Arakelov.Eigenspaces.FrameExchange
import GaussianModel.Arakelov.Eigenspaces.LowCoefficientDigits
import GaussianModel.Arakelov.MatrixModules.ExternalProduct

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Arakelov.Eigen
open GaussianCohomology Matrix Filter Topology GaussianVarieties Setting Ground GaussianFoundations GaussianFoundations.Laurent
open RankTwoForms.Planes (Adm)
open Arakelov.Transfer (Link Ruler Generic Val pascal Allowed letter Letter)
open GaussianVarieties.Transfer (Term)
open Fintype (card)
open scoped Kronecker
variable [Ground] [Plain] {J Λ ν α : Type} [Fintype J] [Fintype Λ] [DecidableEq Λ] [Fintype ν] [DecidableEq ν] {S : Set Site} {h ε : ℝ} {U : Ruler}

theorem adm_map {x : τ → Qbar} (h : Adm x) (σ : Qbar →+* Qbar) : Adm (σ <| x ·) := admissible_iff_adm.1 ((admissible_iff_adm.2 h).map σ)

def twist (σ : Qbar →+* Qbar) : Action Ops (Adm (τ := τ)) := admissibleSiteAction.hom.comp ((Arakelov.Legs.mapRing fun _ => σ).restrict _ _ fun _ h => Arakelov.Legs.map_mem h _ (adm_map · σ))

theorem twist_mat {V W : τ → Type} [∀ i, Fintype (V i)] [∀ i, Fintype (W i)] (σ l) (P : Place Λ V) (Q : Place Λ W) {f} (h : Entries Adm f) :
    (twist σ).mat l P Q f = admissibleSiteAction.mat l P Q (f · |>.map σ) := Matrix.ext fun p q =>
  ((twist σ).op_eq (Place.mat_mem P Q h p q)).trans ((admissibleSiteAction.op_eq _).symm.trans (congrArg _ (Place.mat_mapRing ..)))

theorem entries_map {V W : τ → Type} {f : ∀ i, Matrix (V i) (W i) Qbar} (h : Entries Adm f) (σ : Qbar →+* Qbar) : Entries Adm (f · |>.map σ) :=
  h.map₂ h (fun x _ => σ x) (fun h _ => adm_map h σ) fun _ p q => ⟨p, q, p, q, rfl⟩

theorem generic (σ l) {b} (ι : Link τ U b) : Generic (twist σ) l (ι.place Λ ν) (Subtype.val (p := Entries Adm)) := by
  have rank {V W : τ → Type} [∀ i, Fintype (V i)] [∀ i, Fintype (W i)] (P : Place Λ V) (Q : Place Λ W) {f} (h : Entries Adm f) :
      Tendsto (fun i => ((f i).rank / τ.N i ^ card Λ : ℝ)) τ.𝒰 (𝓝 (mrank ((twist σ).mat l P Q f))) := by
    simpa only [twist_mat _ _ _ _ h, GaussianVarieties.Transfer.rank_map] using tendsto_rank l P Q (entries_map h σ)
  have one : (twist σ).mat l (ι.place Λ ν) (ι.place Λ ν) (fun _ => 1) = 1 := by simp [Action.mat, place_one]
  refine ⟨fun P Q _ h => (tendsto_nhds_unique (rank P Q h) ((Transfer.tendsto_share Q _).congr fun _ => by rw [GaussianVarieties.Transfer.rank_rows]; rfl)).le, one, Subtype.prop, fun A => ?_⟩
  classical
  obtain ⟨a, e⟩ := Transfer.mat_subst one Subtype.prop A
  simpa only [Transfer.frank, e, Transfer.Discrete.mrank_eq] using rank ((ι.place Λ ν).copies _) ((ι.place Λ ν).copies _) a

variable (J Λ U) in
structure Scene where
  {b : J → ℕ}
  link (j : J) : Link τ U (b j)
  z : J → Z
  scale : ∃ β > 0, ∀ j, b j = β * modulus (z j)
  legs : Λ ↪ Site
  plain : ¬U.free

variable (Λ ν U) in
abbrev Mats := ∀ u, Matrix (ν × (Λ → Fin (U.w u))) (ν × (Λ → Fin (U.w u))) Qbar

namespace Scene
variable (𝔖 : Scene J Λ U) {A B : Mats Λ ν U}

variable (ν) in
abbrev κ (j) := ν × (Λ → Fin (𝔖.b j))
variable (ν) in
abbrev M := ∀ j, Matrix (𝔖.κ ν j) (𝔖.κ ν j) Ops

def filter : Filter U := ⨆ j, map (𝔖.link j) τ.𝒰

theorem eventually {p : U → Prop} : (∀ᶠ u in 𝔖.filter, p u) ↔ ∀ j, ∀ᶠ i in τ.𝒰, p (𝔖.link j i) := eventually_iSup
variable (ν) in
def adm : Subring (Mats Λ ν U) where
  carrier := {A | ∀ j, Entries Adm fun i => A (𝔖.link j i)}
  zero_mem' _ := .zero
  one_mem' _ := .one (Adm.const 1)
  neg_mem' h j := (h j).neg
  add_mem' h k j := (h j).add (k j)
  mul_mem' h k j := (h j).mul (k j) ((𝔖.link j).place Λ ν).poly Adm.mul

def act (A : Mats Λ ν U) : 𝔖.M ν := fun j => (twist (gal (𝔖.z j))).mat 𝔖.legs ((𝔖.link j).place Λ ν) ((𝔖.link j).place Λ ν) fun i => A (𝔖.link j i)

def hom : 𝔖.adm ν →+* 𝔖.M ν := .mk' ⟨⟨(𝔖.act ·), funext fun j => (generic _ _ (𝔖.link j)).one⟩, fun A B => funext fun j => by
    simp only [act, Pi.mul_apply]; exact (Action.mat_mul _ _ _ _ (A.2 j) (B.2 j)).symm⟩
  fun A B => funext fun j => Action.mat_add _ _ _ (A.2 j) (B.2 j)

theorem act_mul (a : A ∈ 𝔖.adm ν) (b : B ∈ 𝔖.adm ν) : 𝔖.act (A * B) = 𝔖.act A * 𝔖.act B := 𝔖.hom.map_mul ⟨A, a⟩ ⟨B, b⟩
theorem act_add (a : A ∈ 𝔖.adm ν) (b : B ∈ 𝔖.adm ν) : 𝔖.act (A + B) = 𝔖.act A + 𝔖.act B := funext fun j => by
  simp only [act, Pi.add_apply]; exact Action.mat_add _ _ _ (a j) (b j)
@[simp] theorem act_zero : 𝔖.act (ν := ν) 0 = 0 := by simpa using 𝔖.act_add (ν := ν) (zero_mem _) (zero_mem _)
theorem act_neg (a : A ∈ 𝔖.adm ν) : 𝔖.act (-A) = -𝔖.act A := eq_neg_of_add_eq_zero_left (by rw [← 𝔖.act_add (neg_mem a) a, neg_add_cancel, act_zero])
@[simp] theorem act_one : 𝔖.act (ν := ν) 1 = 1 := 𝔖.hom.map_one
theorem isUnit (adm : A ∈ 𝔖.adm ν) (h : ∀ᶠ u in 𝔖.filter, IsUnit (A u)) : IsUnit (𝔖.act A) := Pi.isUnit_iff.2 fun j => by
  have : mrank (𝔖.act A j) = card (𝔖.κ ν j) := (congrArg _ (twist_mat _ _ _ _ (adm j))).trans <| tendsto_nhds_unique (tendsto_rank _ _ _ (entries_map (adm j) _))
    ((generic (.id _) 𝔖.legs (𝔖.link j)).tendsto_card.congr' ((𝔖.eventually.1 h j).mono fun _ h => by beta_reduce; rw [GaussianVarieties.Transfer.rank_map, rank_of_isUnit _ h]))
  obtain ⟨y, e⟩ := vecMul_surjective_iff_exists_left_inverse.1 ((surjective_iff_linearMapRealRank (f := (𝔖.act A j).vecMulLinear)).2 (this.ge.trans' (by simp)))
  exact isUnit_iff_exists.2 ⟨y, ext_iff_vecMul.2 fun v => (injective_iff_linearMapRealRank (f := (𝔖.act A j).vecMulLinear)).2 (this.ge.trans' (by simp)) (by simp [mul_assoc, e]), e⟩

inductive Light (S : Set Site) : ℝ → (𝔖.M ν)ˣ → Prop
  | of {x : (𝔖.M ν)ˣ} {D : L.Div} : 0 ≤ D → (∀ j p q, Lies S (x.1 j p q) ∧ (toMap (x.1 j p q)).Mor 0 fun _ => D) → Light S (ddeg D) x
  | inv {a x} : Light S a x → Light S a x⁻¹
  | mul {a b x y} : Light S a x → Light S b y → Light S (a + b) (x * y)
  | le {a b x} : Light S a x → a ≤ b → Light S b x

def IsLight (S : Set Site) (ε : ℝ) (r : ∀ j, F →+* Matrix (𝔖.κ ν j) (𝔖.κ ν j) Ops) : Prop := ∃ x, 𝔖.Light S ε x ∧ ∀ j, ∃ u : Opsˣ, Lies S u.1 ∧ IsLow ε u ∧
  ∀ y, r j y * x.1 j = x.1 j * scalar _ (u * toOps (actOp (𝔖.z j) y) * u⁻¹.1)

variable (ν S) in
structure Descent where
  ℱ : Filter (∀ j, F →+* Matrix (𝔖.κ ν j) (𝔖.κ ν j) Ops)
  neBot : ℱ.NeBot
  light : ∀ ε > 0, ∀ᶠ r in ℱ, 𝔖.IsLight S ε r
  units (u v : ν) : 𝔖.act (fun _ => single u v 1 ⊗ₖ 1) ∈ ops ℱ
  jets (m : Λ × Qbar × ℝ) : 𝔖.act (fun _ => 1 ⊗ₖ Line.jet _ m) ∈ ops ℱ

def _root_.Arakelov.Eigen.conj {M : Type} [Ring M] (u : Mˣ) : M →+* M := MulSemiringAction.toRingHom _ _ (ConjAct.toConjAct u)
@[simp] theorem _root_.Arakelov.Eigen.conj_apply {M : Type} [Ring M] (u : Mˣ) (x) : conj u x = u * x * u⁻¹.1 := rfl

theorem _root_.Arakelov.Eigen.actOp_const (z) (c : R) : actOp z (const c) = const c := onOps_const z _

variable {𝔖} (𝒟 : 𝔖.Descent ν S)

def Descent.ring : Subring (Mats Λ ν U) where
  carrier := {A | A ∈ 𝔖.adm ν ∧ 𝔖.act A ∈ ops 𝒟.ℱ}
  zero_mem' := ⟨zero_mem _, by simp⟩
  one_mem' := ⟨one_mem _, by simp⟩
  neg_mem' h := ⟨neg_mem h.1, by rw [𝔖.act_neg h.1]; exact neg_mem h.2⟩
  add_mem' h k := ⟨add_mem h.1 k.1, by rw [𝔖.act_add h.1 k.1]; exact add_mem h.2 k.2⟩
  mul_mem' h k := ⟨mul_mem h.1 k.1, by rw [𝔖.act_mul h.1 k.1]; exact mul_mem h.2 k.2⟩

end Scene
end Arakelov.Eigen
