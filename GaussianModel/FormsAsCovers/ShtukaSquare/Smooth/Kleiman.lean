import GaussianModel.FormsAsCovers.ShtukaSquare.Smooth.ApproximateSplitting

noncomputable section
namespace FormsAsCovers.Blur
open GaussianFoundations.Laurent QuaternionForms

variable {R 𝔾 Ω : Type} [Sections R] [Group 𝔾] [MulSemiringAction 𝔾 R] [Finite Ω] {Y : Geometry R} {Gen Rel : Set (ℝ × (Ω → R))} {C w t T r ε : ℝ}
  (sym : Y.Symmetric 𝔾) (strong : Y.Strong 𝔾) (hom : Y.Uniform 𝔾 C) (M : Y.Quotient) (fin : Rel.Finite) (rel : ∀ p ∈ Rel, ∀ ω, p.2 ω ∈ sec R p.1)
include sym strong hom fin rel

theorem mean_upper (fin' : Gen.Finite) (gen : ∀ p ∈ Gen, p.1 = w ∧ ∀ ω, p.2 ω ∈ sec R w) (pos : 0 < t) (le : C * t ≤ T)
    (count : tensorLen Y.G Y.Γ ⊥ Gen Rel (w + t) < .ofReal (r * Y.len (Y.Γ t))) (p : 0 < ε) :
    InMean (fun g : 𝔾 => tensorLen M.G M.Γ M.Z (mapColumns (g • ·) Gen) (mapColumns (g • ·) Rel) (w + T)) (.ofReal (r * M.size T + ε)) := by
  have := fin.fintype; have := fin'.fintype; have := Fintype.ofFinite Ω
  have e (p : Gen) (t) : w + t - p.1.1 = t := by simp [(gen p p.2).1]
  simp only [tensorLen, spanOf_map, e]
  refine mean_upper_family sym strong hom M (fun p : Gen => (gen p p.2).2) (fun p : Rel => rel p p.2) pos le ?_ p
  simpa only [tensorLen, spanOf, iSup_subtype', e, Pi.bot_apply, Submodule.map_bot, iSup_bot, sup_bot_eq] using count

end FormsAsCovers.Blur
