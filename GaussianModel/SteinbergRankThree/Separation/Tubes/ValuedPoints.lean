import GaussianModel.SteinbergRankThree.Separation.Tubes.CentralPairs
import GaussianModel.RankTwo.Foundations.LatticeBases.ReducedTests

noncomputable section
namespace SteinbergRankThree.Separation.Tubes
open GaussianFoundations GaussianFoundations.Galois Maass Filter Topology RankTwoForms RankTwoForms.ValuedField

variable [Datum] {Z : Flow} {W : Weil Z} {K : Lin} [Tensor K] [Complete K] {σ : Action Z K} (𝓜 : Model W σ)

structure Stage where
  t : Finset (𝓜.Fn.Sub Unit) × ℕ
  L : Lin
  [tensor : Tensor L]
  [valued : ValuedField L]

attribute [instance] Stage.tensor Stage.valued

def stages : Filter (Stage 𝓜) := comap Stage.t atTop

def tame : Submonoid W.pairs where
  carrier := {φ | (∀ V C, Set.MapsTo (fun X => 𝓜.act φ X) (𝓜.v.slim V C) (𝓜.v.slim V C)) ∧ ∀ k, G.realPart k = 1 → Commute φ (translation W (G.toGt k))}
  one_mem' := ⟨fun _ _ X r => by simpa, by simp⟩
  mul_mem' a b := ⟨fun V C X r => by simpa only [𝓜.act.mul_apply] using b.1 V C (a.1 V C r), fun k e => (a.2 k e).mul_left (b.2 k e)⟩

variable {𝓜} in
theorem regular_tame (φ : tame 𝓜) : Set.MapsTo (fun X => 𝓜.act φ X) 𝓜.v.regular 𝓜.v.regular := fun _ =>
  Or.imp (const_act 𝓜 _) fun ⟨T, m, g, ψ, f, e⟩ =>
    let ⟨T, m, g, ψ, s, w, e⟩ := φ.2.1 _ _ ⟨T, m, g, ψ, f.small, f.wide, e⟩
    ⟨T, m, g, ψ, ⟨𝓜.v.subset m, s, w⟩, e⟩

def ofReal : ArchimedeanGroup₂ →* tame 𝓜 := ((translation W).comp (G.toGt.comp G.real)).codRestrict _ fun r =>
  ⟨mapsTo_slim_translation 𝓜 _, fun _ e => ((commute_real e r).symm.map G.toGt).map (translation W)⟩

def ofCentre : centre W →* tame 𝓜 := (centre W).subtype.codRestrict _ fun φ => ⟨mapsTo_slim_centre 𝓜 φ, fun _ _ => commute_translation φ _⟩

@[fun_prop] theorem continuous_ofReal : Continuous (ofReal 𝓜) :=
  ((continuous_const.prodMk G.continuous_real.subtype_val).subtype_mk _).subtype_mk _

@[fun_prop] theorem continuous_ofCentre : Continuous (ofCentre 𝓜) := continuous_subtype_val.subtype_mk _

theorem act_ofReal (r) (X : 𝓜.Fn.Sub Unit) : 𝓜.act (ofReal 𝓜 r) X = 𝓜.v.act (G.toGt (G.real r)) X := act_translation ..

variable {𝓜}

@[ext] structure Stage.Pt (s : Stage 𝓜) where
  val : 𝓜.Fn.Sub Unit → s.L.Sub Unit
  isValue : 𝓜.v.IsValue val
  keeps (φ) : 𝓜.v.Keeps s.t fun X => val (𝓜.act φ X)

variable {s : Stage 𝓜}

instance : MulAction (tame 𝓜) s.Pt where
  smul φ x := ⟨fun X => x.val (𝓜.act φ X),
    x.isValue.comp ⟨fun _ => by simp, fun _ _ => (𝓜.act φ).map_perm ..,
      fun {s} _ => ((congrArg rk ((𝓜.act φ).map_finsetSup s id)).symm.trans ((𝓜.act φ).rk_eq _)).le⟩ (regular_tame φ),
    fun χ => by simpa only [𝓜.act.mul_apply] using x.keeps (χ * φ)⟩
  one_smul x := Stage.Pt.ext (funext fun X => congrArg x.val (𝓜.act.one_apply X))
  mul_smul φ χ x := Stage.Pt.ext (funext fun X => congrArg x.val (𝓜.act.mul_apply φ χ X))

instance : MulAction ArchimedeanGroup₂ s.Pt := .compHom _ (ofReal 𝓜)
instance : MulAction (centre W) s.Pt := .compHom _ (ofCentre 𝓜)

theorem val_real (r : ArchimedeanGroup₂) (x : s.Pt) (X) : (r • x).val X = x.val (𝓜.v.act (G.toGt (G.real r)) X) := congrArg x.val (act_ofReal ..)

def Same (x y : s.Pt) : Prop := ∀ X, 𝓜.v.const X → x.val X = y.val X

namespace Same
variable {x y z : s.Pt} (h : Same x y)
include h

theorem symm : Same y x := fun X c => (h X c).symm
theorem left (r : ArchimedeanGroup₂) : Same (r • x) y := fun X c => by rw [val_real, 𝓜.v.act_const _ c, h X c]
theorem right (r : ArchimedeanGroup₂) : Same x (r • y) := (h.symm.left r).symm
theorem smul (φ : centre W) : Same (φ • x) (φ • y) := fun _ c => h _ (const_act 𝓜 _ c)
end Same

variable (B : 𝓜.v.regular) (θ : ℝ) (x y z : s.Pt)

def far : ℝ := if 0 < θ then excMod θ (x.val B) (y.val B) else exc (red (x.val B)) (red (y.val B))

structure Laws (a : ℝ) (O : Set ArchimedeanGroup₂) : Prop where
  pos : 0 < a
  compact : IsCompact O
  mem_nhds : O ∈ 𝓝 1
  free {V} : V ∈ 𝓝 1 → ∃ δ > 0, ∀ᶠ s in stages 𝓜, ∀ x : s.Pt, ∀ r ∈ O, far B 0 (r • x) x ≤ δ + δ → r ∈ V
  gap {C : Set (tame 𝓜)} {ε : ℝ} : IsCompact C → 0 < ε → ∃ c > 0, ∀ᶠ s in stages 𝓜, ∀ x y : s.Pt, Same x y → ∀ θ > 0, far B θ x y ≤ a / 2 →
    ∃ r ∈ O, ∀ φ ∈ C, far B (c * θ) (φ • r • x) (φ • y) ≤ ε
  double : ∃ τ : centre W, 0 < Z.pos τ.1.1.1 ∧ ∀ δ > 0, ∀ᶠ s in stages 𝓜, ∀ x y : s.Pt, Same x y → ∀ θ > 0, far B θ x y ≤ a / 2 →
    ∃ r ∈ O, far B 0 (r • x) y ≤ δ ∧ far B (2 * θ) (r • τ • x) (τ • y) ≤ a / 4

end SteinbergRankThree.Separation.Tubes
