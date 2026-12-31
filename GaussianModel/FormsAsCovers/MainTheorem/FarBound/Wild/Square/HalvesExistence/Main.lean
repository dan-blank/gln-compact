import GaussianModel.FormsAsCovers.MainTheorem.FarBound.Wild.Square.HalvesExistence.LineProduct
import GaussianModel.FormsAsCovers.MainTheorem.FarBound.Wild.Square.HalvesExistence.ThinTermFractions

noncomputable section

namespace FormsAsCovers.Summit.Far.Halves

open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Laurent Grand Filter Topology Set FormsAsCovers.Powers FormsAsCovers.Summit.Diagonal.True OpHom Counted
open Grand.Variety hiding Term
open Grand.Limit (IsConvex majorant)
open scoped Pointwise Grand.Volume

def _root_.FormsAsCovers.Summit.Source.Hom.after {a b c : ℕ} {U : Source a} {V : Source b} {W : Source c} (f : V.Hom W) (g : U.Hom V) : U.Hom W where
  emb := f.emb.comp g.emb
  exp := f.exp.comp g.exp
  injective := f.injective.comp g.injective
  const _ := by simp [f.const, g.const]
  small := (f.small.comp g.small).congr fun _ => funext fun _ => by simp [Cover.Model.image, Finset.image_image, ofFEmb_comp]; rfl
  mono h := by rw [ofFEmb_comp]; exact f.mono (g.mono h)

variable {P P' Q ι : Type} {d d' n : ℕ} [FormsAsCovers.Graph.Meets d P] [FormsAsCovers.Graph.Meets d' P'] [Limit.Divisors Q] {W : Counted P} {W' : Counted P'} {L : Lin} [World L] [Arith L]
  [HasField n] [NeZero n] {𝓖 : Grand.Setting L n} [Fintype ι] {A A₀ : W.Atlas} {B : W'.Atlas}

def rest (Y : B.Places Q) (o : W'.J) : Kind Y.model where
  Is a _ := ∃ ψ : W'.E, ψ o = 0 ∧ (∀ᶠ m in atTop, ψ ∈ (B.piece m).V) ∧ W'.x ψ = a
  one := ⟨0, rfl, by simp, by simp⟩
  mul := by rintro _ _ _ _ ⟨φ, a, h, rfl⟩ ⟨ψ, b, k, rfl⟩; exact ⟨φ + ψ, by simp [a, b], (h.and k).mono fun _ h => add_mem h.1 h.2, AddChar.map_add_eq_mul ..⟩

theorem rest_is (Y : B.Places Q) {o m} {ψ : (B.piece m).V} (z : ψ.1 o = 0) (u) : (rest Y o).Is ((B.piece m).chart.x ψ) u :=
  ⟨ψ, z, (eventually_ge_atTop m).mono fun _ l => B.mono l ψ.2, ((B.piece m).x ψ).symm⟩

theorem val_mem_rest (Y : B.Places Q) {o m ψ} (i : ψ ∈ (B.piece m).V) (z : ψ o = 0) : (Y.val · ψ) ∈ (rest Y o).cone :=
  Kind.unit_mem (K := rest Y o) (n := m) (ψ := ⟨ψ, i⟩) fun _ => rest_is Y (by simp [z]) _

structure Beside (H : W.Fibres 𝓖 Unit) (H' : W'.Fibres 𝓖 ι) (i : ι) (f : W.Hom W'.toSource) where
  factor : f.emb.comp (H.emb ()) = H'.emb i
  wide (X : Lin.Sub _ (Unit ⊕ Unit)) : H.wide X → H'.wide (f.emb X)
  proj : W'.E →+ W.E
  left (ψ) : proj (f.exp ψ) = ψ
  rest (ψ) : (ψ - f.exp (proj ψ)) (H'.index i) = 0
  base (ψ) : f.exp (H.hom.exp ψ) (H'.index i) = 0

namespace Beside

variable {H : W.Fibres 𝓖 Unit} {H' : W'.Fibres 𝓖 ι} {i : ι} {f : W.Hom W'.toSource} (b : Beside H H' i f) {C : H.base.Small} {C' : H'.base.Small} (S : Split H C A)

include b in
theorem change_f (s) : f.change.hom (H.f () s) = H'.f i s := (f.change_emb _).trans (by rw [Source.Fibres.f, ← b.factor, ofFEmb_comp]; rfl)

def gens : Set W'.F := emb _ W'.F '' {a : Op W'.Ω | H'.wide a.graph} ∪ W'.x '' {ψ | S.π (b.proj ψ) = 0} ∪ ⋃ j ≠ i, range (H'.f j)

set_option maxHeartbeats 800000 in
theorem exists_wider (good : IsGood P H C A) (S' : Split H' C' B) (Y : B.Places Q) :
    ∃ w : Wider Y.model (good.fibred A.places S), w.change = f.change ∧ range (@emb w.Λ W'.F _ _ w.consts) = (Diagonal.True.field (b.gens S) : Set W'.F) := by
  obtain ⟨Λ, _, c, e⟩ := exists_subfield (s := b.gens S) _ (swaps_range W'.K W'.F)
    (range_subset_iff.2 fun a => subset_field _ (.inl (.inl ⟨_, wide_const H' a, W'.scalars.adjoins.1 a⟩))) (by
      rintro g _ ((⟨a, m, rfl⟩ | ⟨ψ, m, rfl⟩) | m)
      exacts [.inl (.inl ⟨g • a, by simpa using H'.wide.perm_mem g m, map_smul ..⟩), .inl (.inr ⟨ψ, m, (W'.scalars.scalar ..).symm⟩),
        let ⟨j, h, a, e⟩ := mem_iUnion₂.1 m; .inr (mem_iUnion₂.2 ⟨j, h, g • a, by rw [map_smul, e]⟩)])
  let _ : Consts Λ W'.F := ⟨c⟩
  have mem {a} (m : a ∈ b.gens S) : a ∈ range c := e.ge (subset_field _ m)
  obtain ⟨Δ, old, new⟩ := Variables.exists_point W'.scalars (S.π.comp b.proj) (.id _ - (f.exp.comp S.σ).comp (S.π.comp b.proj)) fun _ _ (e : S.π _ = S.π _) => by simp [e]
  refine ⟨⟨f.change, f.onto, Λ, fun a => e.ge (map_mem_field _ ?_ (S.range.le ⟨a, rfl⟩)), top_unique (S'.product.top.ge.trans (field_le (isSub_field _) ?_)), fun _ => ?_, Δ,
    fun a => field_le (isSub_eq Δ.toRingHom (UltraPower.diag late).toRingHom) ?_ (e.le ⟨a, rfl⟩),
    DFunLike.congr_fun (f := Δ.comp f.change.hom) (g := (UltraPower.map late f.change.hom).comp S.Δ) (Laurent.Generates.ext W.scalars.generates ?_)⟩, rfl, e⟩
  · rintro _ (⟨a, m, rfl⟩ | ⟨ψ, m, rfl⟩) <;> apply subset_field
    exacts [.inl (.inl ⟨_, by simpa using b.wide _ m, (f.change_emb a).symm⟩), .inl (.inr ⟨_, by rwa [mem_ofPred, b.left], (f.change_x ψ).symm⟩)]
  · let T := Diagonal.True.field (range c ∪ range (f.change.hom <| S.product.z ·) ∪ ⋃ i, range (f.change.hom.comp (S.product.f i)))
    have base {a} (m : a ∈ b.gens S) : a ∈ T := subset_field _ (.inl (.inl (mem m)))
    have x (ψ) : W'.x ψ ∈ T := by
      rw [← add_sub_cancel (f.exp (S.σ (S.π (b.proj ψ)))) ψ, AddChar.map_add_eq_mul]
      exact mul_mem (subset_field _ (.inl (.inr ⟨_, f.change_x _⟩))) (base (.inl (.inr ⟨_, by simp [b.left, S.inv], rfl⟩)))
    refine union_subset (union_subset (S'.range.le.trans (field_le (isSub_field _) (union_subset (fun _ m => base (.inl (.inl m))) (forall_mem_image.2 fun _ _ => x _))))
      (forall_mem_range.2 fun _ => x _)) (iUnion_subset fun j => forall_mem_range.2 fun s => ?_)
    obtain rfl | h := eq_or_ne j i
    exacts [subset_field _ (.inr (mem_iUnion.2 ⟨(), s, b.change_f s⟩)), base (.inr (mem_iUnion₂.2 ⟨j, h, s, rfl⟩))]
  · have x (ψ) : W'.x ψ ∈ Diagonal.True.field (S'.product.rest i) :=
      S'.x_eq ψ ▸ mul_mem (subset_field _ (S'.product.scalar_mem ..)) (subset_field _ (.inl (.inl (S'.x_mem (by simp [S'.inv])))))
    rw [show f.change.hom.comp _ = H'.f i from DFunLike.ext _ _ b.change_f]
    intro z ω r p h t m
    refine S'.product.apart i p h t (field_le (isSub_field _) ?_ m)
    refine (union_subset (union_subset (e.le.trans (field_le (isSub_field (S'.product.rest i)) (union_subset (union_subset
      (forall_mem_image.2 fun _ m => subset_field _ (.inl (.inl (S'.wide_mem m)))) (forall_mem_image.2 fun _ _ => x _)) fun _ m => subset_field _ (.inr m))))
        (forall_mem_range.2 fun _ => mem_of_eq_of_mem (f.change_x _) (x _))) ?_)
    simp
  · rintro _ ((⟨a, -, rfl⟩ | ⟨ψ, e : _ = _, rfl⟩) | m)
    exacts [old a, (new ψ).trans (by simp [e, show ∀ ω, Line.chi ω (0 : S.E) = 1 from (Line.exists_chi S.E).choose_spec.2.1]), let ⟨_, _, _, e⟩ := mem_iUnion₂.1 m; e ▸ old _]
  have rat (q) : f.change.hom (Line.rat W.K W.F q) = Line.rat W'.K W'.F q := RingHom.congr_fun (Subsingleton.elim (f.change.hom.toRingHom.comp _) _) q
  rintro (a | ψ) <;> simp [old, new, S.old, S.new, b.left, rat]

end Beside

end FormsAsCovers.Summit.Far.Halves
