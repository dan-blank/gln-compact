import AnabelianGeometry.AbsoluteGrothendieckConjecture.TraceDistribution.CrossedHomomorphisms.Defs
import AnabelianGeometry.AbsoluteGrothendieckConjecture.SecondMomentCircles.SupportOnEigenvectors.PresentationsHeisenberg

namespace AbsoluteGrothendieck.SecondMomentModules.Mod
open Polynomial AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules AbsoluteGrothendieck.SecondMomentDistributions.MM
noncomputable section

variable (p : ℕ) [Fact p.Prime]

section Group
variable {F : Type} [Group F] [TopologicalSpace F]

theorem s2_ext {V : Subgroup F} {g : ℕ} {a b : Fin g → V} (hS : SurfSys p V g a b)
    {P : Type} [Group P] [Finite P] (hP : IsPGroup p P) {t t' : V →* P}
    (ht : IsLocallyConstant t) (ht' : IsLocallyConstant t') (ha : ∀ i, t (a i) = t' (a i))
    (hb : ∀ i, t (b i) = t' (b i)) : t = t' := by
  have h1 := congrArg t hS.2.1
  rw [map_list_prod, List.map_ofFn, map_one] at h1
  obtain ⟨t0, -, hu⟩ := hS.2.2 P hP (fun i => t (a i)) (fun i => t (b i))
    (by simpa [Function.comp_def, map_mul, map_inv] using h1)
  rw [hu t ⟨ht, fun i => rfl, fun i => rfl⟩, hu t' ⟨ht', fun i => (ha i).symm, fun i => (hb i).symm⟩]

variable {V : Subgroup F} {h : ℕ} {π : Fin h → F → ℤ_[p]} {g : ℕ} {a b : Fin g → V}

end Group

end
end AbsoluteGrothendieck.SecondMomentModules.Mod
