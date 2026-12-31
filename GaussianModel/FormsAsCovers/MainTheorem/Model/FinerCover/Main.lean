import GaussianModel.FormsAsCovers.MainTheorem.Model.FinerCover.DensePlaces
import GaussianModel.FormsAsCovers.MainTheorem.Model.FinerCover.CompositumMaps

noncomputable section
namespace FormsAsCovers.Summit
open Grand Grand.Limit FormsAsCovers.Graph FormsAsCovers.Period FormsAsCovers.Cover.Model Filter NumberField Finer
open GaussianFoundations (Lin World)
open Twin (π)
open scoped Grand.Volume

variable {L : Lin} [World L] [Arith L] {n : ℕ} [HasField n] [NeZero n] [IsPrincipalIdealRing (𝓞 (Fld n))] [IsGauss (Fld n)] {𝓖 : Grand.Setting L n}
  {𝓗 : Grand.Setting L (Graph.base n)} {S₀ S : Total.Surface L n} {T₀ : Total 𝓖 𝓗 S₀} {T : Total 𝓖 𝓗 S}

namespace Total.Hom
variable (f : T₀.Hom T)

open Classical in
def pull (u : T₀.P → ℝ) (p : T.P) : ℝ := if h : Over.val (f.surface.place (T.place p)) = 0 then 0 else u (f.exists_place p h).choose

theorem pull_cases (p : T.P) : (Over.val (T.place p)).comp f.surface.wide = 0 ∧ (∀ u, f.pull u p = 0) ∨
    ∃ q, (Over.val (T.place p)).comp f.surface.wide = Over.val (T₀.place q) ∧ (∀ u, f.pull u p = u q) ∧ majorant q ≤ majorant p ∧ weak q ≤ weak p := by
  rw [← f.surface.val_place]
  exact (em _).imp (fun z => ⟨z, fun _ => dite_eq_left z⟩) fun z => have k := (f.exists_place p z).choose_spec; ⟨_, congrArg _ k.1.symm, fun _ => dite_eq_right z, k.2⟩

theorem isPull : IsPull f.pull := by
  refine ⟨fun p => (f.pull_cases p).symm.imp (·.imp fun _ => (·.2.1)) And.right, fun {u} c => (T.places.convex_iff _).2 ⟨fun ε z => ?_, ?_⟩⟩
  · obtain ⟨Δ, k, l⟩ := T₀.places.inscribes c ε z
    refine ⟨_, k.comp f.surface.wide, fun p => ?_⟩
    obtain ⟨a, b⟩ | ⟨q, a, b, x, y⟩ := f.pull_cases p <;> simp only [a, b, k.toric.map_zero]
    · constructor <;> linarith [mul_pos z (majorant_pos p), mul_pos z (weak_pos p)]
    · constructor <;> nlinarith [l q]
  obtain ⟨M, z, l⟩ := c.isDivisor.exists_le
  refine ⟨M, fun p => ?_⟩
  obtain ⟨-, b⟩ | ⟨q, -, b, x, -⟩ := f.pull_cases p <;> rw [b]
  exacts [abs_zero.trans_le (mul_pos z (majorant_pos p)).le, (l q).trans (by gcongr)]

theorem val_exp (p ψ) : T.val p (f.surface.exp 𝓖 𝓗 ψ) = f.pull (T₀.val · ψ) p := by
  refine (congrArg (Over.val _) (f.surface.back_exp ψ)).trans ?_
  obtain ⟨a, b⟩ | ⟨q, a, b, -⟩ := f.pull_cases p <;> exact (DFunLike.congr_fun a _).trans (b (T₀.val · ψ)).symm

theorem ne_zero (p : T.Seen) : Over.val (f.surface.place (T.place p.1)) ≠ 0 := fun z =>
  p.2 (AddMonoidHom.ext fun φ => by simpa [Over.val] using DFunLike.congr_fun z (φ, 0))

def below (p : T.Seen) : T₀.P := (f.exists_place p.1 (f.ne_zero p)).choose

@[simp] theorem place_below (p) : T₀.place (f.below p) = f.surface.place (T.place p.1) := (f.exists_place p.1 (f.ne_zero p)).choose_spec.1

theorem pull_seen (u) (p : T.Seen) : f.pull u p.1 = u (f.below p) := dite_eq_right (f.ne_zero p)

theorem pulls ⦃u : T₀.P → ℝ⦄ (c : IsConvex u) : IsConvex (u ∘ f.below) := fun _ z =>
  ⟨_, f.isPull.convex c, fun p => by simpa [pull_seen] using (mul_pos z (majorant_pos p.1)).le⟩

def twin (x : T.SeenTwin) : Twin T₀.under := ⟨fun i => f.below (x.at' i), by
  simp only [under, place_below]; exact congrArg (fun r => (r.1, r.2 ∘ f.surface.index)) x.1.same⟩

@[simp] theorem π_twin (i x) : π i (f.twin x) = f.below (x.at' i) := rfl

abbrev source : T₀.counted.Hom T.counted.toSource := f.surface.source f.ground

variable {A₀ : T₀.counted.Atlas} {A : T.counted.Atlas}

def hom (m : ∀ k, f.source.Maps (A₀.piece k) (A.piece k)) : A₀.model.Hom A.model f.pull :=
  Counted.Atlas.hom m f.isPull (fun ψ => funext (f.val_exp · ψ)) ⟨1, one_pos, fun p => by
    obtain ⟨-, b⟩ | ⟨q, -, b, -, l⟩ := f.pull_cases p <;> rw [b, one_mul]; exacts [(weak_pos p).le, l]⟩

abbrev square (h₀ : T₀.HasSquare) (h : T.HasSquare) : h₀.counted.Hom h.counted.toSource := f.surface.power f.ground h₀.full h.full (by have := T.rank; omega)

variable {h₀ : T₀.HasSquare} {h : T.HasSquare} {B₀ : h₀.counted.Atlas} {B : h.counted.Atlas}

include f in
theorem hasSquare (h : T₀.HasSquare) : T.HasSquare := Total.hasSquare ⟨f.ground ▸ h.full.1, h.full.2, h.full.3⟩

end Total.Hom

namespace LieCover
open GaussianFoundations GaussianFoundations.Integers FormsAsCovers.Powers FormsAsCovers.Close
variable {Z : GaussianFoundations.Flow} {W : Integers.Cover (thetaCode L) Z} {Λ : LanglandsGroupTheory.Labels W (Fld n)} {Fr : Ideles.DegOne (Fld n) → flow Λ}

structure _root_.FormsAsCovers.Summit.Total.IsTarget (T : Total 𝓖 𝓗 S) : Prop where
  reweighted : T.HasExplicitMajorants
  persists : T.Persists
  square : T.HasSquare
  finiteDim : ∃ (Y : _) (N : Integers.Cover (thetaCode L) Y), FiniteDim Y ∧ S.F = .of N

variable (abs : LanglandsGroupTheory.IsAbsolute W) (true : Λ.IsTrue (Fast.ordinary L n)) (frob : AreFrobenius Λ Fr)
include abs true frob

end LieCover
end FormsAsCovers.Summit
