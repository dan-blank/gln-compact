import GaussianModel.RationalPoints.Elliptic.Sites.Basic
import GaussianModel.RationalPoints.Elliptic.Product
import GaussianModel.RationalPoints.Elliptic.CommutingPairs.OrdinaryPoints
import GaussianModel.RationalPoints.Scalars.Tensor

noncomputable section
namespace GaussianFoundations.Points
open Lin.Sub Variety
variable {k : Type} [Field k] [Ground k] {ι κ μ X Y Z : Type} [Finite ι] [Finite κ] [Finite μ] [Variety k X] [Variety k Y] [Variety k Z]
  {L L' : Lin} [Module k L.M] [Linear k L] [Module k L'.M] [Linear k L'] {E : X → Submodule k (ι → k)} {F : Y → Submodule k (κ → k)}
  {K : Class L} [K.HasScalars k]

theorem mem_mixed_iff_sup {A : L.Sub ι} {B : L.Sub κ} {x} : x ∈ mixed (A : Set (ι → L.M)) (B : Set (κ → L.M)) ↔ x ∈ A.left κ ⊔ B.right ι := by
  simp [mixed, mem_sup, Set.mem_add]

namespace LPoint

theorem mem_const_line (p : X) (j) {x} :
    x ∈ VPoint.const L.M p (fun p => line (proj p j)) ↔ x ∈ (⊤ : L.Sub Unit).scalarMap₂ (.of fun i _ => coord (proj p j) i) := by
  rw [VPoint.const_apply _ (.lineOf j), line, mem_ordinary_span]
  exact ⟨fun ⟨w, e⟩ => ⟨fun _ => w, trivial, by simp [e, act_eq]⟩, fun ⟨w, _, e⟩ => ⟨w (), by simp [← e, act_eq]⟩⟩

theorem exists_const (p : X) : ∃ P : LPoint X L, P.base = ⊤ ∧ P.toV = .const L.M p := exists_toV _ ⊤ (by simp) fun j => ⟨_, fun _ => mem_const_line p j⟩

variable (L) in
def const (p : X) : LPoint X L := (exists_const p).choose

instance (p : X) : (const L p).Full := ⟨(exists_const p).choose_spec.1⟩
@[simp] theorem toV_const (p : X) : (const L p).toV = .const L.M p := (exists_const p).choose_spec.2

theorem const_lines (p : X) (j) : (const L p).lines j = (⊤ : L.Sub Unit).scalarMap₂ (.of fun i _ => coord (proj p j) i) := by
  ext; rw [← mem_toV, toV_const, mem_const_line]

theorem const_in (p : X) : (const L p).In K := ⟨by simp, fun j => const_lines (L := L) p j ▸ K.kmap K.top⟩
@[simp] theorem map_const (p : X) {φ : X → Y} (m : Morphism φ) : (const L p).map φ = const L (φ p) := toV_injective (by simp)

open Classical in
variable (X) in
def ofLines (W : L.Sub Unit) (A : Idx X → L.Sub (Fin 4)) : LPoint X L :=
  if h : ∃ P : LPoint X L, P.base = W ∧ ∀ j, P.lines j = A j then h.choose else const L (proj.symm 0)

theorem ofLines_eq {P : LPoint X L} {W A} (b : P.base = W) (l : ∀ j, P.lines j = A j) : ofLines X W A = P := by
  have h : ∃ P : LPoint X L, P.base = W ∧ ∀ j, P.lines j = A j := ⟨P, b, l⟩
  simp only [ofLines, h, dite_true]
  exact ext_line (h.choose_spec.1.trans b.symm) fun j => (h.choose_spec.2 j).trans (l j).symm

instance (A : Idx X → L.Sub (Fin 4)) : (ofLines X ⊤ A).Full := by
  unfold ofLines; split_ifs with h
  exacts [⟨h.choose_spec.1⟩, inferInstance]

variable (P : LPoint X L) (Q : LPoint Y L)

def Flat (B : L.Sub μ) : Prop :=
  ∀ ⦃ι κ : Type⦄ [Finite ι] [Finite κ] (f : Matrix κ ι k) ⦃E : X → Submodule k (ι → k)⦄ ⦃F⦄, Subbundle E → Subbundle F →
    (∀ p, (E p).map (actₗ k f) = F p) → (P F).tens B ≤ ((P E).tens B).scalarMap₂ (kroneckerOneRight μ f)

structure Commute : Prop where
  left {ι : Type} [Finite ι] {F : Y → Submodule k (ι → k)} : Subbundle F → P.Flat (Q F)
  right {ι : Type} [Finite ι] {E : X → Submodule k (ι → k)} : Subbundle E → Q.Flat (P E)

def prod : LPoint (X × Y) L := ofLines _ (P.base ⊓ Q.base) (Sum.elim (P.lines · ⊓ Q.base.pow _) (Q.lines · ⊓ P.base.pow _))

instance [P.Full] [Q.Full] : (P.prod Q).Full := by simp only [prod, base_eq_top, inf_idem]; infer_instance

variable {P Q}

theorem Flat.toV (h : P.Flat (Q F)) : P.toV.Flat (Q.toV F) := fun _ _ _ _ f _ _ a b e y m => by
  obtain ⟨x, n, rfl⟩ := h f a b e (x := y) (by simpa using m)
  exact ⟨x, by simpa using n, by simp⟩

namespace Commute
variable (h : P.Commute Q)
include h

omit [Ground k] in
theorem symm : Q.Commute P := ⟨h.right, h.left⟩

theorem toV : P.toV.Commute Q.toV := ⟨fun b => (h.left b).toV, fun b => (h.right b).toV⟩

theorem isProd : P.toV.IsProd Q.toV (P.prod Q).toV := by
  obtain ⟨R, r⟩ := h.toV.exists_prod
  have l (j : Idx X ⊕ Idx Y) x : x ∈ R (fun p => line (proj p j)) ↔ x ∈ Sum.elim (P.lines · ⊓ Q.base.pow _) (Q.lines · ⊓ P.base.pow _) j := by
    obtain j | j := j
    exacts [(r.mem_fst (.lineOf j)).trans (by simp), (r.mem_snd (.lineOf j)).trans (by simp)]
  obtain ⟨R, b, rfl⟩ := exists_toV R (P.base ⊓ Q.base) (by simp [r.base]) fun j => ⟨_, l j⟩
  rwa [prod, ofLines_eq b fun j => Lin.Sub.ext (l j)]

theorem prod_base : (P.prod Q).base = P.base ⊓ Q.base := Lin.Sub.ext fun x => (SetLike.ext_iff.1 h.isProd.base (x ()) :)
theorem prod_fst (b : Subbundle E) : P.prod Q (fun p => E p.1) = P E ⊓ Q.base.pow ι := Lin.Sub.ext fun _ => (h.isProd.mem_fst b).trans (by simp)
theorem prod_snd (b : Subbundle F) : P.prod Q (fun p => F p.2) = Q F ⊓ P.base.pow κ := Lin.Sub.ext fun _ => (h.isProd.mem_snd b).trans (by simp)

theorem prod_tensor (b : Subbundle E) (b' : Subbundle F) : P.prod Q (fun p => tensor (E p.1) (F p.2)) = (P E).tens (Q F) := by
  ext; rw [← mem_toV, h.isProd.tensor_eq b b']; simp

theorem prod_pres {G : X × Y → Submodule k (μ → k)} (b : Subbundle G) (e : Pres G) :
    P.prod Q G = (P.base ⊓ Q.base).pow μ ⊓ ((P e.E₁).tens (Q.base.pow e.κ) ⊔ (P.base.pow e.ι).tens (Q e.E₂)).scalarComap e.f := by
  ext; rw [← mem_toV, h.isProd.mem_pres b e]; simp [h.prod_base, mem_sup, Submodule.mem_sup]

end Commute

theorem pres_eq (R : LPoint Z L) [R.Full] {φ : Z → X} {ψ : Z → Y} (m : Morphism φ) (m' : Morphism ψ) {G : X × Y → Submodule k (μ → k)}
    (b : Subbundle G) (e : Pres G) :
    R (fun p => G (φ p, ψ p)) = ((R fun p => e.E₁ (φ p)).left e.κ ⊔ (R fun p => e.E₂ (ψ p)).right e.ι).scalarComap e.f := by
  have r : (R.map φ).toV.IsProd (R.map ψ).toV (R.map fun p => (φ p, ψ p)).toV := ⟨fun a b => by
    ext; rw [mem_toV, map_apply _ _ ((a.comp Prod.fst).tensor (b.comp Prod.snd)), R.tensor_eq (m.pull a) (m'.pull b), mem_tensor]
    simp only [mem_toV, map_apply _ _ a, map_apply _ _ b, mem_tens]⟩
  ext x
  simpa [-toV_map, b, e.bundle₁, e.bundle₂, mem_sup, Submodule.mem_sup] using r.mem_pres b e (x := x)

def Separate [Sited L] (P : LPoint X L) (Q : LPoint Y L) : Prop :=
  ∀ ⦃ι κ : Type⦄ [Finite ι] [Finite κ] (E : X → Submodule k (ι → k)) (F : Y → Submodule k (κ → k)), Indep (P E) (Q F)

namespace Separate
variable [Tensor L] [Siteless k L]

omit [Ground k] [Siteless k L] in
theorem symm (h : P.Separate Q) : Q.Separate P := fun _ _ _ _ E F => (h F E).symm

theorem of_lines [P.Full] [Q.Full] (h : ∀ j l, Indep (P.lines j) (Q.lines l)) : P.Separate Q := fun _ _ _ _ E F =>
  In.mem (K := Apart (Q F)) ⟨by simp, fun j => Indep.symm (In.mem (K := Apart (P.lines j)) ⟨by simp, fun l => (h j l).symm⟩ F)⟩ E

theorem commute (h : P.Separate Q) : P.Commute Q :=
  ⟨fun _ _ _ _ _ f _ _ a b e => by rw [P.image f a b e, scalarMap_tensor (h _ _)], fun _ _ _ _ _ f _ _ a b e => by rw [Q.image f a b e, scalarMap_tensor (h.symm _ _)]⟩

end Separate
end LPoint
end GaussianFoundations.Points
