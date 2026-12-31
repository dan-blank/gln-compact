import GaussianModel.FormsAsCovers.MainTheorem.FarBound.Wild.Tame.NearlyRegularComplexes
import GaussianModel.FormsAsCovers.MainTheorem.FarBound.LongSheaves.Rounding
import GaussianModel.FormsAsCovers.MainTheorem.Transport.StabilityConditions.Main
import GaussianModel.FormsAsCovers.MainTheorem.Robustness.Hodge.NearbyPolarisationRegularity
import GaussianModel.FormsAsCovers.MainTheorem.Boundary.Layers.ConeRounding

noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace FormsAsCovers.Summit.Far.Tame

open CategoryTheory Limits RamanujanBound GenericFibreTheory.Rational Filter Finset Transport Transport.Frame Robustness.Ranks Robustness.Hodge
open Grand.Limit (Divisors IsConvex)
open FormsAsCovers.Shear (tw twAdd)
open FormsAsCovers.Language.Thick (coh)
open FormsAsCovers.Rate.Fast (toSpaces)

variable {P : Type} [Divisors P] {d : ℕ} {X : Summit.Model P d} {Y Y' : X.Over} {H : (convex P).Convex} {h u a : Deg H} {D : Set (P → ℝ)} {c K : ℝ}

structure Under (h : Deg H) (c : ℝ) (F : Y'.Cx H) (E : Y.Cx H) : Prop where
  size : size h F ≤ c * size h E
  thin ⦃θ : ℝ⦄ ⦃v g : Deg H⦄ : θ ∈ Set.Icc 0 1 → IsConvex v.1 → IsAmple (Y.all.rich H) (g - v) → Dom (Y.all.rich H) (θ • h) g →
    thin (injective Y' H) h v F ≤ c * (thin (injective Y H) h g E + θ * Transport.size h E)

theorem small_mono (s : AreSmall Y D (c • h)) (nef : h ∈ (Y.all.rich H).nef) (l : c ≤ K) : AreSmall Y D (K • h) :=
  fun Z m => (s Z m).imp_right (.imp fun _ => .imp_right (·.of_le nef l))

theorem dom_nsmul (nef : h ∈ (Y.all.rich H).nef) (n : ℕ) : Dom (Y.all.rich H) ((n : ℝ) • h) (n • h) := (Dom.refl (nsmul_mem nef n)).congr (by module) rfl

variable (Y) in
abbrev equation (g : Deg H) : Axes.Form (Y.all.deg H) := ⟨g, _, Tests.Filtration.of_mem g 1, (Subring.mem_center_iff.1 (Y.all.cen g 1).2 · |>.symm)⟩

theorem seen_of_kills [NeZero d] {z σ} {E : Y.Cx H} (f : IsSharp (Y.all.rich H) h c z σ) (fin : D.Finite) (s : AreSmall Y D (tiny d c • h))
    (b : σ.Between (-(2 * Real.pi / 3)) (Real.pi / 6) E) (e : ∀ g : Deg H, g.1 ∈ D → Shear.sec (Y.all.cen g 1) g E = 0) :
    Seen (Y.all.rich H) σ (defects Y H ∅) (tiny d c • h) ((2 * tiny d c) • h) E → Seen (Y.all.rich H) σ (defects Y H D) (tiny d c • h) ((2 * tiny d c) • h) E := fun ⟨x, l⟩ => by
  obtain ⟨p, q, -⟩ := tiny_spec (d := d) f.one_le
  choose! y k using fun g m => seen_of_sec (k := tiny d c • h) f p q (s.dom m) b (e g m)
  obtain ⟨w, le⟩ := ((fin.preimage Subtype.val_injective.injOn).image y).bddAbove
  refine ⟨max x w, ?_⟩
  rintro ε p L _ (rfl | ⟨g, m, rfl⟩) a i
  exacts [(l ε p L _ (.inl rfl) a i).trans (by gcongr; simp), (k g m ε p L _ rfl a i).trans (by gcongr; exact le_max_of_le_right (le ⟨g, m, rfl⟩))]

theorem exists_toCoh (E : Y.Sheaf H) (fin u) : ∃ f : (toSpaces.obj ⟨E.M, fin⟩).twist u ⟶ coh 0 ((tw _ _ u).obj E.cx),
    ∀ a, IsConvex (a + u).1 → IsIso (f.app a) ∧ irreg ((tw _ _ u).obj E.cx) a = 0 := by
  let e := HomologicalComplex.singleObjHomologySelfIso (.up ℤ) 0 E.M
  let L : Rounding (Y.all.axes H) {a | IsConvex a.1} E.M := ⟨(HomologicalComplex.single _ (.up ℤ) 0).obj E.M, E.cx.2, E.regular,
    fun a _ j n => (GrMod.eval _ _ a).map_isZero (HomologicalComplex.isZero_single_obj_homology _ _ _ _ n), e.hom, fun a _ => ((GrMod.eval _ _ a).mapIso e).isIso_hom⟩
  let g := (GrMod.mapCoefficientsFunctor _ (toQuot _)).map e.inv ≫ toCoh L
  obtain ⟨i⟩ := Rate.Fast.rows_tw 0 u E.cx
  let f : toSpaces.obj ⟨E.M, fin⟩ ⟶ coh 0 E.cx := ⟨fun a => ObjectProperty.homMk (g.app a), fun a b s => ObjectProperty.hom_ext _ (g.comm a b s)⟩
  refine ⟨(⟨fun a => f.app (a + u), fun a b s => f.comm (a + u) (b + u) s⟩ : (toSpaces.obj ⟨E.M, fin⟩).twist u ⟶ (coh 0 E.cx).twist u) ≫ i.inv, fun a m => ⟨?_, ?_⟩⟩
  · exact (ObjectProperty.isoMk (X := (toSpaces.obj ⟨E.M, fin⟩).obj (a + u)) (Y := (coh 0 E.cx).obj (a + u)) _
      ((GrMod.eval _ _ (a + u) ⋙ toQuot _).mapIso e.symm ≪≫ @asIso _ _ _ _ _ (Rate.Roof.isIso_toRows (L.saturated _ m) 0)) ≪≫ (GrMod.eval _ _ a).mapIso i.symm).isIso_hom
  exact irreg_tw.trans (sub_eq_zero.2 ((L.row_eq m).trans (L.len_eq m).symm))

section
variable {G B S R : Type} [AddCommGroup G] [DecidableEq G] [Module ℝ G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜] {𝔹 : Axes 𝒜 d} [Ring R]
  [BigLength R] (A : Language.Rich 𝔹) (𝔸 : Axes 𝒜 d) (M : GrMod 𝒜 (Spaces R)) (K N : ℕ)

def Serves (η : ℝ) (a : G) : Prop := a ∈ A.nef ∧ K • 𝔸.h - a ∈ A.nef ∧ ∀ n ≤ N, koszulHomologyLength₃ 𝔸 M (𝔸.h + n • 𝔸.h) ≤ η ∧ koszulHomologyLength₃ 𝔸 M (a + n • 𝔸.h) ≤ η

def Tracks (Q : 𝔹.Mod R) : Prop := ∀ ⦃η a⦄, Serves A 𝔸 M K N η a → |len ((coh 0 Q).obj a) - len (M.obj a)| + irreg Q a ≤ N * η ∧
  ∀ b s, Serves A 𝔸 M K N η b → miss (coh 0 Q) a b s ≤ miss M a b s + 2 * (N * η)

end

end FormsAsCovers.Summit.Far.Tame
