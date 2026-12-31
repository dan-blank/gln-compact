import GaussianModel.Arakelov.Lattices.SheafRing

noncomputable section
namespace Arakelov.Lattice
open GaussianVarieties Setting Ground GaussianFoundations GaussianFoundations.Sheaf Function
open scoped ENNReal
variable [Ground] {ι κ V V' V'' : Type} [Finite ι] [Finite κ] [AddCommGroup V] [Module Tame V] [AddCommGroup V'] [Module Tame V'] [AddCommGroup V''] [Module Tame V'']

variable (V) in
def Pieces : Type := Big →ₗ[Tame] V deriving AddCommGroup

def Pieces.val : Pieces V ≃+ (Big →ₗ[Tame] V) := .refl _

theorem Pieces.ext {x y : Pieces V} (h : ∀ p, x.val p = y.val p) : x = y := val.injective (LinearMap.ext h)

instance : Module Arrows (Pieces V) where
  smul a x := Pieces.val.symm (x.val ∘ₗ a.val)
  one_smul _ := rfl
  mul_smul _ _ _ := rfl
  smul_zero _ := rfl
  smul_add _ _ _ := rfl
  add_smul _ _ x := Pieces.ext fun _ => map_add x.val ..
  zero_smul x := Pieces.ext fun _ => map_zero x.val

def lift : (V →ₗ[Tame] V') →+ Pieces V →ₗ[Arrows] Pieces V' :=
  .mk' (fun g => ⟨⟨fun x => Pieces.val.symm (g ∘ₗ x.val), fun _ _ => Pieces.ext fun _ => map_add g ..⟩, fun _ _ => rfl⟩) fun _ _ => rfl

def piece (X : L.Sheaf ι) : ((ι → Tame) →ₗ[Tame] V) →+ Pieces V := .mk' (fun f => Pieces.val.symm (f ∘ₗ proj X)) fun _ _ => rfl

def Pieces.on (x : Pieces V) (X : L.Sheaf ι) : (ι → Tame) →ₗ[Tame] V := x.val ∘ₗ inc X

variable (V) in
abbrev Lat := Submodule Arrows (Pieces V)

abbrev Lat.push (N : Lat V) (g : V →ₗ[Tame] V') : Lat V' := N.map (lift g)
abbrev Lat.pull (N : Lat V') (g : V →ₗ[Tame] V') : Lat V := N.comap (lift g)

variable {Y : L.Sheaf κ} {X F G : L.Sheaf ι} {m : Mat κ ι} {f f' : (ι → Tame) →ₗ[Tame] V} {g : V →ₗ[Tame] V'} {N P : Lat V} {N' : Lat V'} {x : Pieces V}
  {U U' : Submodule Tame V} {r : ℝ≥0∞}

@[simp] theorem lift_val (p) : (lift g x).val p = g (x.val p) := rfl
@[simp] theorem lift_id : lift (.id : V →ₗ[Tame] V) = .id := rfl
@[simp] theorem lift_piece : lift g (piece X f) = piece X (g ∘ₗ f) := rfl
@[simp] theorem ofIntMatrix_one : ofIntMatrix (M := V) (1 : Mat ι ι) = .id := LinearMap.ext (by simp)
theorem piece_congr (h : ∀ u ∈ vectors (sat X), f u = f' u) : piece X f = piece X f' := Pieces.ext fun p => h _ (proj_mem X p)

theorem piece_on {u} (h : u ∈ vectors (sat X)) : (piece X f).on X u = f u := congrArg f (proj_inc h)

theorem gen_smul (h : Into Y X m) (x : Pieces V) : gen Y X m • x = piece Y (x.on X ∘ₗ ofIntMatrix m) := Pieces.ext fun p => congrArg x.val (gen_apply h p)

theorem gen_piece (h : Into Y X m) : gen Y X m • piece X f = piece Y (f ∘ₗ ofIntMatrix m) := (gen_smul h _).trans (piece_congr fun _ k => piece_on (h.vectors k))

def Has (N : Lat V) (F : L.Sheaf ι) (f : (ι → Tame) →ₗ[Tame] V) : Prop := Colon N ⊤ (piece ⊤ f) F

theorem has_iff : Has N F f ↔ ∃ (κ : Type) (_ : Finite κ) (Y : L.Sheaf κ) (m : _), piece Y (f ∘ₗ ofIntMatrix m) ∈ N ∧ F ≤ Y.map m := by
  simp only [Has, Colon, Into.top, gen_piece, true_and]

theorem has_pull : Has (N'.pull g) F f ↔ Has N' F (g ∘ₗ f) := .rfl

namespace Has
theorem anti (l : G ≤ F) (h : Has N F f) : Has N G f := Colon.anti l h
theorem mono (l : N ≤ P) (h : Has N F f) : Has P F f := Colon.mono l h
theorem sup (h : Has N F f) (k : Has N G f) : Has N (F ⊔ G) f := Colon.sup h k
theorem add (h : Has N F f) (k : Has N F f') : Has N F (f + f') := Colon.add h k
theorem neg (h : Has N F f) : Has N F (-f) := by simpa [Has, Colon] using h
theorem sub (h : Has N F f) (k : Has N F f') : Has N F (f - f') := sub_eq_add_neg f f' ▸ h.add k.neg
theorem of_mem (h : piece X f ∈ N) : Has N X f := has_iff.2 ⟨ι, ‹_›, X, 1, by simpa⟩
theorem push (h : Has N F f) (g : V →ₗ[Tame] V') : Has (N.push g) F (g ∘ₗ f) := has_pull.1 (h.mono (Submodule.le_comap_map ..))

theorem zero (h : ∀ u ∈ vectors (sat F), f u = 0) : Has N F f := of_mem (by simp [piece_congr (f' := 0) h])
theorem congr (h : Has N F f) (e : ∀ u ∈ vectors (sat F), f u = f' u) : Has N F f' := by simpa using h.sub (zero (f := f - f') (by simpa [sub_eq_zero]))

theorem sum {α : Type} {s : Finset α} {f : α → _} (h : ∀ a ∈ s, Has N F (f a)) : Has N F (∑ a ∈ s, f a) := Finset.sum_induction _ _ (fun _ _ => add) (zero (by simp)) h

theorem inf (h : Has N F f) (k : Has P F f) : Has (N ⊓ P) F f := by
  obtain ⟨_, _, Y, m, i, h, e⟩ := h
  have e : (Y ⊓ F.comap m).map m = F := by rw [Lin.Sub.map_inf_comap, inf_eq_right.2 e]
  obtain ⟨_, _, Z, n, j, k, l⟩ := (Colon.gen_iff i).2 ⟨inf_le_left, e.symm ▸ k⟩
  exact e ▸ ((Colon.gen_iff i).1 ((Colon.of_mem (N := N ⊓ P) j ⟨N.smul_mem _ h, k⟩).anti l)).2
end Has

namespace AdditiveSheafSize
variable (μ : AdditiveSheafSize)

def piece (F : L.Sheaf ι) (f : (ι → Tame) →ₗ[Tame] V) (P : Lat V) : ℝ≥0∞ := ⨅ (G) (_ : Has P G f), μ.of F G

end AdditiveSheafSize

def inside (U : Submodule Tame V) : Lat V := ⟨⟨⟨{x | ∀ p, x.val p ∈ U}, fun h k p => U.add_mem (h p) (k p)⟩, fun _ => U.zero_mem⟩, fun _ _ h _ => h _⟩

@[gcongr] theorem inside_mono (h : U' ≤ U) : inside U' ≤ inside U := fun _ k p => h (k p)
@[simp] theorem inside_top : inside (⊤ : Submodule Tame V) = ⊤ := top_unique fun _ _ _ => trivial
@[simp] theorem inside_bot : inside (⊥ : Submodule Tame V) = ⊥ := bot_unique fun _ h => Pieces.ext h

variable (V) in
structure Sieve where
  maps {ι : Type} [Finite ι] : L.Sheaf ι → AddSubgroup ((ι → Tame) →ₗ[Tame] V)
  comp {ι κ : Type} [Finite ι] [Finite κ] {X : L.Sheaf ι} {Y : L.Sheaf κ} {m : Mat κ ι} : Into Y X m → ∀ f ∈ maps X, f ∘ₗ ofIntMatrix m ∈ maps Y

theorem Sieve.exists_on (Q : Sieve V) (h : f ∈ Q.maps X) (Y : L.Sheaf κ) : ∃ f' ∈ Q.maps Y, ∀ u ∈ vectors (sat Y), (piece X f).on Y u = f' u :=
  have ⟨_, i, e⟩ := exists_overlap Y X
  ⟨_, Q.comp i f h, fun u k => congrArg f (e u k)⟩

def Sieve.lat (Q : Sieve V) : Lat V :=
  let H : AddSubgroup (Pieces V) :=
    { carrier := {x | ∀ ⦃ι : Type⦄ [Finite ι] (X : L.Sheaf ι), ∃ f ∈ Q.maps X, ∀ u ∈ vectors (sat X), x.on X u = f u}
      zero_mem' _ _ _ := ⟨0, zero_mem _, fun _ _ => rfl⟩
      add_mem' h k _ _ X := have ⟨_, p, e⟩ := h X; have ⟨_, q, d⟩ := k X; ⟨_, add_mem p q, fun u m => congr($(e u m) + $(d u m))⟩
      neg_mem' h _ _ X := have ⟨_, p, e⟩ := h X; ⟨_, neg_mem p, fun u m => congr(-$(e u m))⟩ }
  suffices ∀ a : Arrows, ∀ x ∈ H, a • x ∈ H from ⟨H.toAddSubmonoid, this⟩
  fun a => by
    refine Arrows.induction (fun X Y m i x h _ _ Z => ?_) (by simp) (by simp) (by simp +contextual [add_smul, add_mem]) (by simp +contextual [mul_smul]) a
    obtain ⟨f, p, e⟩ := h X
    rw [gen_smul i, piece_congr (f' := f ∘ₗ ofIntMatrix m) fun _ k => e _ (i.vectors k)]
    exact Q.exists_on (Q.comp i f p) Z

end Arakelov.Lattice
