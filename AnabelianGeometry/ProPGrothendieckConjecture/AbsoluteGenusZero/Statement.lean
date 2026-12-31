import AnabelianGeometry.ProPGrothendieckConjecture.CuspidalExtensions.Assembly.Main
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.HyperbolicCurveGroup

noncomputable section
namespace ProPGrothendieck.AbsoluteGenusZero
open NumberField ProPGrothendieck.CuspidalExtension ProPGrothendieck.SurfaceActionLimitTower
open ProPGrothendieck.MeasureValuedCocycles (Pf cy)
variable (p : ℕ) [Fact p.Prime]
def H1 {G : Type} [Group G] [TopologicalSpace G] (S : Set G) : Submodule ℚ_[p] (G → ℚ_[p]) :=
  Submodule.span ℚ_[p] {l | Continuous l ∧ (∀ x y, l (x * y) = l x + l y) ∧ ∀ x ∈ S, l x = 0}
section
variable {p} {K Ω G : Type} [Field K] [Field Ω] [Algebra K Ω] [Group G] [TopologicalSpace G] (S : Set G) (R : (Ω ≃ₐ[K] Ω) → (G → G) → Prop)
variable (p)
def IsCompleteCurveQuotient : Prop := ∃ (k : IntermediateField K Ω) (Ω' : Type) (_ : Field Ω') (_ : Algebra k Ω') (_ : IsAlgClosed Ω') (M : IntermediateField k Ω') (θ : Ω →ₐ[k] Ω')
  (T : H1 p (MaxProPUnramifiedKernel M ∅ p : Set (Ge M)) →ₗ[ℚ_[p]] H1 p S), FiniteDimensional K k ∧ Cv M ∅ ∧ Function.Surjective T ∧
    ∀ (s : Ω' ≃ₐ[M] Ω') g c, (∀ y, θ (g y) = s (θ y)) → R g c → ∀ l l' : H1 p (MaxProPUnramifiedKernel M ∅ p : Set (Ge M)), (∀ u v : Ge M, v.1 = s * u.1 * s⁻¹ → l'.1 u = l.1 v) → (T l').1 = (T l).1 ∘ c
end
def PadicComplexHoms {G : Type} [Group G] [TopologicalSpace G] (S : Set G) : Set (G → ℂ_[p]) := {l | Continuous l ∧ (∀ x y, l (x * y) = l x + l y) ∧ ∀ x ∈ S, l x = 0}
section
variable {Ω Ω' : Type} [Field Ω] [Field Ω'] [Algebra Ω Ω'] {r : ℕ} (C : Fin r → IntermediateField Ω Ω')
abbrev CurveHomProduct := ∀ i, Submodule.span ℂ_[p] (PadicComplexHoms p (MaxProPUnramifiedKernel (C i) ∅ p : Set (Ge (C i))))
def CurveCorrespondenceOperators : Set (Module.End ℂ_[p] (CurveHomProduct p C)) := {B | ∃ (i j : Fin r) (a : Ω' ≃ₐ[Ω] Ω') (N : OpenNormalSubgroup (Ge (C j))) (f : N → Ge (C i)), (∀ u z, (f u).1 (a z) = a (u.1.1 z)) ∧
  ∀ l, (∀ k ≠ j, B l k = 0) ∧ ∀ u : N, (B l j).1 u = ∑ᶠ t : Ge (C j) ⧸ N.toSubgroup, (l i).1 (f (MulAut.conjNormal (H := N.toSubgroup) t.out u))}
variable {p}
def IsCurvePermutingAction (g : Ω → Ω) (σ : Equiv.Perm (Fin r)) (a : Fin r → RingAut Ω') (ρ : Module.End ℂ_[p] (CurveHomProduct p C)) : Prop := ∀ i, (∀ c, a i (algebraMap Ω Ω' c) = algebraMap Ω Ω' (g c)) ∧
  (∀ z, a i z ∈ C (σ i) ↔ z ∈ C i) ∧ ∀ l (u : Ge (C i)) (v : Ge (C (σ i))), (∀ z, v.1 (a i z) = a i (u.1 z)) → (ρ l (σ i)).1 v = (l i).1 u
variable {Γ H : Type} [Group Γ] [TopologicalSpace Γ] [AddCommGroup H] [Module ℂ_[p] H] (π : Γ → Ω → Ω) (η : Γ →* Module.End ℂ_[p] H) (Z : Subfield ℂ_[p])
def IsCurveMotiveRealization (ε : Module.End ℂ_[p] (CurveHomProduct p C)) (B : Set (H →ₗ[ℂ_[p]] CurveHomProduct p C)) : Prop := ∃ (σ : Γ →* Equiv.Perm (Fin r)) (a : Γ → Fin r → RingAut Ω') (ρ : Γ → Module.End ℂ_[p] (CurveHomProduct p C)),
  (∀ i, Cv (C i) ∅ ∧ ∀ z ∈ C i, IsOpen {e | σ e i = i ∧ a e i z = z} ∧ ∀ e e', a (e' * e) i z = a e' (σ e i) (a e i z)) ∧ (∀ e, IsCurvePermutingAction C (π e) (σ e) (a e) (ρ e) ∧ Commute ε (ρ e) ∧
    ∀ T ∈ B, T ∘ₗ η e = ρ e ∘ₗ T) ∧ ε ∈ Submodule.span Z (CurveCorrespondenceOperators p C) ∧ ε * ε = ε ∧ ε ≠ 0 ∧ ε.range = ⨆ T ∈ B, T.range
def IsCutOutOfCurves : Prop := ∃ (Ω' : Type) (_ : Field Ω') (_ : Algebra Ω Ω') (_ : IsAlgClosed Ω') (r : ℕ) (C : Fin r → IntermediateField Ω Ω') (ε : _) (B : _), IsCurveMotiveRealization C π η Z ε B
end
end ProPGrothendieck.AbsoluteGenusZero
