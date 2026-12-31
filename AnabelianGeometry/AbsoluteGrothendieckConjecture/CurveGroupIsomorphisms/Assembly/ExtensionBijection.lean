import AnabelianGeometry.AbsoluteGrothendieckConjecture.CurveGroupIsomorphisms.Statement
import AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalCurves.InducedIsomorphisms.VertexIsomorphisms

namespace AbsoluteGrothendieck.CurveGroupIsomorphisms.GermsToIsomorphisms
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.ClassGroupPTorsion AbsoluteGrothendieck.MarkedGraphOfGroups AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal
open AbsoluteGrothendieck.L0 (Qb)
open AbsoluteGrothendieck.CrossedProductExtension (Fx)
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem noUnramifiedPQuotient_of_ker_eq_inertiaClosure {M F : Type} [Field M] [Algebra (Qb p) M] [Group F] {S : Finset (Place (Qb p) M)}
    {π : GaM M →* F} (h : ∀ γ : GaM M, π γ = 1 ↔ InAll S γ) : KernelHasNoUnramifiedPQuotient p S π :=
  fun _ _ _ _ _ _ ht γ => ht γ ((h γ).1 γ.2)

end
end AbsoluteGrothendieck.CurveGroupIsomorphisms.GermsToIsomorphisms
