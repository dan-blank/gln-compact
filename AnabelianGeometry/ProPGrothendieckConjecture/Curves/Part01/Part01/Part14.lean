import AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part01.Part01.Part12
import AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part01.Part01.Part13
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.NodalFibres.PlacesBaseChange
import AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part07.Part02
import AnabelianGeometry.ProPGrothendieckConjecture.CuspidalExtensions.Assembly.FiniteOrderExponent
import AnabelianGeometry.ProPGrothendieckConjecture.CuspidalExtensions.Assembly.AddedCuspUniqueness

noncomputable section
namespace ProPGrothendieck.CurveTowers.A.P
open Filter IntermediateField Multiplicative ProPGrothendieck.AbsoluteGenusZero ProPGrothendieck.CurveTowers.G
open AbsoluteGrothendieck.L0 (Qb)
open ProPGrothendieck.MeasureValuedCocycles (Pf)
variable {p : ℕ} [Fact p.Prime]
section
variable {A B : Type} [Group A] [TopologicalSpace A] [Group B] [TopologicalSpace B]
theorem Bl_of_continuous_mulEquiv (φ : A ≃* B) (c : Continuous φ) (c' : Continuous φ.symm) {R : (B →* ℂ_[p]) → Prop} {R' : (A →* ℂ_[p]) → Prop} (i : ∀ ψ, R ψ → R' (ψ.comp φ.toMonoidHom)) (b : ContainsCharacterBall p R) : ContainsCharacterBall p R' := by
  obtain ⟨l, k, l1, l2⟩ := b
  refine ⟨l.comp φ.toMonoidHom, k, l1.comp c, fun m m1 m2 => (l2 (m.comp φ.symm.toMonoidHom) (m1.comp c') fun y => by simpa using m2 (φ.symm y)).mono fun _ ⟨θ, ψ, a, b, d⟩ => ⟨θ, _, a, fun y => ?_, i ψ d⟩⟩
  simpa using b (φ y)
end
variable {Ω : Type} [Field Ω] [Algebra (Qb p) Ω] [IsAlgClosed Ω] {Y : Su p} {M : IntermediateField (Qb p) Ω} {C : Set (ValuationSubring M)} {h : Ge M →* Y.Q} {T : BranchedGaloisCover (Qb p) Y.Q} {ε : T.KK →ₐ[Qb p] Ω}
  (G : HyperbolicCurves.IsProPCurveGroup p C h) (t : brT h T ε)
include G t
end ProPGrothendieck.CurveTowers.A.P
