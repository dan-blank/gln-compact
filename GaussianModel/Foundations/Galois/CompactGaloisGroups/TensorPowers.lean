import GaussianModel.Foundations.Galois.CompactGaloisGroups.LocalSubspaces
import GaussianModel.Foundations.Galois.ConstantFieldAxioms

noncomputable section
namespace GaussianFoundations.Galois.Example
open Lin.Sub Equiv
variable {B ι κ : Type} {S T : Finset Site}

abbrev lin (B : Type) : Lin where
  M := (Site → B) → ℚ
  IsSub {ι} A := ∃ (S : Finset Site) (X : Submodule ℚ (Vec B ι)), Local S X ∧ X.toAddSubgroup = A
  top := ⟨∅, ⊤, by simp [Local], rfl⟩
  inf := by rintro _ _ _ _ ⟨S, X, h, rfl⟩ ⟨T, Y, k, rfl⟩; exact ⟨S ∪ T, _, (h.mono (by simp)).inf (k.mono (by simp)), rfl⟩
  map f := by rintro _ ⟨S, X, h, rfl⟩; exact ⟨S, _, h.map f, rfl⟩
  comap f := by rintro _ ⟨S, X, h, rfl⟩; exact ⟨S, _, h.comap f, rfl⟩

def mod (X : (lin B).Sub ι) : Submodule ℚ (Vec B ι) :=
  ⟨X.group.toAddSubmonoid, by obtain ⟨_, _, Y, _, rfl⟩ := X; exact fun r _ => Y.smul_mem r⟩

def Local.sub {X : Submodule ℚ (Vec B ι)} (h : Local S X) : (lin B).Sub ι := ⟨X.toAddSubgroup, S, X, h, rfl⟩

theorem exists_local (X : (lin B).Sub ι) : ∃ S, Local S (mod X) := by obtain ⟨_, S, Y, h, rfl⟩ := X; exact ⟨S, h⟩

theorem congr_piecewise (g : Perm Site) (π : Perm B) (S : Finset Site) (η ω) :
    g.arrowCongr π (S.piecewise η ω) = (S.map g.toEmbedding).piecewise (g.arrowCongr π η) (g.arrowCongr π ω) := by
  ext; simp [Finset.piecewise, apply_ite π]

def move (g : Perm Site) (π : Perm B) (X : (lin B).Sub ι) : (lin B).Sub ι :=
  ⟨((mod X).comap (subst (g.arrowCongr π))).toAddSubgroup, let ⟨S, h⟩ := exists_local X; ⟨_, _, h.subst _ (congr_piecewise g π S), rfl⟩⟩

theorem mem_move {g π} {X : (lin B).Sub ι} {x} : x ∈ move g π X ↔ subst (g.arrowCongr π) x ∈ X := .rfl

theorem move_congr {X : (lin B).Sub ι} (l : Local S (mod X)) {g h : Perm Site} (e : ∀ s ∈ S, g s = h s) : move g 1 X = move h 1 X := by
  refine Lin.Sub.ext fun x => (l _).trans (.trans (Equiv.forall_congr ((h⁻¹ * g).arrowCongr (.refl B)) fun ω => ?_) (l _).symm)
  congr! 1; ext i η; simp only [slice_apply, subst_apply]; congr 1; ext s
  have := e (g.symm s); have := e (h.symm s)
  simp [Finset.piecewise, Perm.mul_def, Perm.inv_def]; grind

variable [Finite B] [Nonempty B] [Finite ι] [Finite κ]

private theorem dim_choose {X : (lin B).Sub ι} (h : Local S (mod X)) : dim (exists_local X).choose (mod X) = dim S (mod X) :=
  ((exists_local X).choose_spec.dim_mono Finset.subset_union_left).symm.trans (h.dim_mono Finset.subset_union_right)

instance : Ranked (lin B) where
  rank X := dim (exists_local X).choose (mod X)
  rank_top := dim_top
  rank_exact f X := by
    have h := (exists_local X).choose_spec
    have b S {κ} : Local S (⊥ : Submodule ℚ (Vec B κ)) := fun x =>
      ⟨by simp +contextual, fun e => funext₂ fun i η => by simpa [Finset.piecewise_same] using congrFun₂ (e η) i η⟩
    rw [dim_choose (X := X.map f) (h.map f), dim_choose (X := X ⊓ ker f) (h.inf ((b _).comap f))]; exact h.dim_exact f
  rank_strictMono := by
    intro ι _ X Y l
    obtain ⟨S, h⟩ := exists_local X; obtain ⟨T, k⟩ := exists_local Y
    replace h := h.mono (T := S ∪ T) (by simp); replace k := k.mono (T := S ∪ T) (by simp)
    simpa only [dim_choose h, dim_choose k] using h.dim_lt k l

theorem Local.rk_eq {X : (lin B).Sub ι} (h : Local S (mod X)) : rk X = dim S (mod X) := dim_choose h

def moveEmb (g : Perm Site) (π : Perm B) : Emb (lin B) (lin B) where
  toHom := .mk' (move g π) (fun _ _ => rfl)
    (fun f X => Lin.Sub.ext fun y => ⟨fun ⟨x, m, e⟩ => ⟨subst (g.arrowCongr π).symm x,
        mem_move.2 (by simpa only [subst_subst, symm_apply_apply] using! m),
        (app_subst ..).trans ((congrArg _ e).trans (by ext; simp only [subst_apply, apply_symm_apply]))⟩,
      fun ⟨x, m, e⟩ => ⟨_, m, e ▸ app_subst ..⟩⟩)
    fun f X => Lin.Sub.ext fun x => iff_of_eq (congrArg (· ∈ X) (app_subst ..))
  rk_eq X := by
    obtain ⟨S, h⟩ := exists_local X
    exact (Local.rk_eq (X := move g π X) (h.subst _ (congr_piecewise g π S))).trans
      ((dim_subst _ (congr_piecewise g π S) (by simp)).trans h.rk_eq.symm)

instance : Sited (lin B) where
  perm g := moveEmb g 1
  perm_one _ := rfl
  perm_mul _ _ _ := rfl
  exists_fixed X := let ⟨S, h⟩ := exists_local X; ⟨S, S.countable_toSet, fun _ => move_congr (h := 1) h⟩

theorem Local.on {X : (lin B).Sub ι} (h : Local S (mod X)) : On S X := ⟨S, le_rfl, S.countable_toSet, fun _ => move_congr (h := 1) h⟩

instance : Tensor (lin B) :=
  .ofRepresentatives (fun A X => ∃ S : Finset Site, S = A ∧ Local S (mod X))
    (fun X => let ⟨S, h⟩ := exists_local X; ⟨S, S.countable_toSet, S, rfl, h⟩)
    (fun g ⟨S, e, h⟩ => ⟨_, by simp [e], h.subst _ (congr_piecewise g 1 S)⟩)
    (by
      rintro ι κ _ _ _ _ X Y - - d ⟨S, rfl, h⟩ ⟨T, rfl, k⟩
      have a := h.mono (T := S ∪ T) (by simp); have b := k.mono (T := S ∪ T) (by simp)
      have m z : z ∈ mod (X.tens Y) ↔ _ := mem_tens (X := X) (Y := Y) (x := z)
      have : Local (S ∪ T) (mod (X.tens Y)) := fun z => by
        simp only [m]
        exact ⟨fun h ω => ⟨fun k => (a _).1 (h.1 k) ω, fun i => (b _).1 (h.2 i) ω⟩,
          fun h => ⟨fun k => (a _).2 fun ω => (h ω).1 k, fun i => (b _).2 fun ω => (h ω).2 i⟩⟩
      rw [this.rk_eq, h.rk_eq, k.rk_eq, h.dim_tens k (by simpa using d) m])

def relabel (π : Perm B) : SitedFieldEmbedding (lin B) (lin B) := ⟨moveEmb 1 π.symm, fun _ _ => rfl⟩

def Within (S : Finset Site) (t : ι → (Site → B) → Site → B) : Prop := ∀ i η ω, t i (S.piecewise η ω) = S.piecewise (t i η) ω

variable {t : ι → (Site → B) → Site → B} (w : Within S t)

def graphMod (t : ι → (Site → B) → Site → B) : Submodule ℚ (Vec B (ι ⊕ Unit)) where
  carrier := {v | ∀ i η, v (.inl i) η = v (.inr ()) (t i η)}
  zero_mem' := by simp
  add_mem' := by simp +contextual
  smul_mem' := by simp +contextual

omit [Finite B] [Nonempty B] [Finite ι] in
include w in
theorem Within.local : Local S (graphMod t) := fun _ =>
  ⟨fun h ω i η => (h i _).trans (congrArg _ (w i η ω)), fun h i η => by simpa [← w i, Finset.piecewise_same] using h η i η⟩

def Within.graph : (lin B).Sub (ι ⊕ Unit) := w.local.sub

omit [Finite B] [Nonempty B] [Finite ι] in
theorem Within.mem {v} : v ∈ w.graph ↔ ∀ i η, v (.inl i) η = v (.inr ()) (t i η) := .rfl

theorem Within.on : On S w.graph := Local.on w.local

theorem Within.fixed (π : Perm B) (c : ∀ i η, t i (π.symm ∘ η) = π.symm ∘ t i η) : relabel π w.graph = w.graph :=
  Lin.Sub.ext fun v => forall_congr' fun i => Equiv.forall_congr ((1 : Perm Site).arrowCongr π.symm) fun η =>
    (congrArg (v (.inr ())) (c i η).symm).congr_right

variable (s : Site) (V V' : Set B)

end GaussianFoundations.Galois.Example
