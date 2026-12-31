import AnabelianGeometry.AbsoluteGrothendieckConjecture.CurveGroupIsomorphisms.Statement
import AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPIsomorphisms.Main

namespace AbsoluteGrothendieck.CurveGroupIsomorphisms.GermsToIsomorphisms
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ClassGroupPTorsion AbsoluteGrothendieck.ProPCurveIsomorphisms AbsoluteGrothendieck.ProPCurveIsomorphisms.ProPIsomorphismAssembly
open AbsoluteGrothendieck.L0 (Qb)
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem germIsomorphism_false_of_preservesCuspClasses (hK : IsoPreservesCuspClasses p) : IsomOverOpenSubgroupFromFields p False := by
  intro hp G1 F _ _ _ _ _ _ ρ1 g n x M _ _ _ _ _ b S π a ε G1' F' _ _ _ _ _ _ ρ1' g' n' x' M' _ _ _ _ _ b' S' π' a' ε'
    σ φ hX hX' ho ho' hn h3 h3' hφ hG
  exact groupIsoFromFieldIsoPosCusps_holds p hp G1 F ρ1 g n x M b S π a ε G1' F' ρ1' g' n' x' M' b' S' π' a' ε' σ φ hX hX' ho ho'
    (hn.resolve_left id) h3 h3' hφ
    (hK hp G1 F ρ1 g n x M b S π a ε G1' F' ρ1' g' n' x' M' b' S' π' a' ε' σ φ hX hX' ho ho' h3 h3' hφ hG).1 hG

theorem germIsomorphism_true_of_preservesCuspClasses (hK : IsoPreservesCuspClasses p) (h0 : IsomTheoremCompleteCurves p) : IsomOverOpenSubgroupFromFields p True := by
  intro hp G1 F _ _ _ _ _ _ ρ1 g n x M _ _ _ _ _ b S π a ε G1' F' _ _ _ _ _ _ ρ1' g' n' x' M' _ _ _ _ _ b' S' π' a' ε'
    σ φ hX hX' ho ho' _ h3 h3' hφ hG
  rcases Nat.eq_zero_or_pos n' with hn | hn
  · obtain ⟨-, e, -⟩ :=
      hK hp G1 F ρ1 g n x M b S π a ε G1' F' ρ1' g' n' x' M' b' S' π' a' ε' σ φ hX hX' ho ho' h3 h3' hφ hG
    subst e
    subst hn
    exact h0 hp G1 F ρ1 g x M b S π a ε G1' F' ρ1' g' x' M' b' S' π' a' ε' σ φ hX hX' ho ho' (by omega) (by omega)
      hφ hG
  · exact germIsomorphism_false_of_preservesCuspClasses hK hp G1 F ρ1 g n x M b S π a ε G1' F' ρ1' g' n' x' M' b' S' π' a' ε' σ φ hX hX' ho ho'
      (Or.inr hn) h3 h3' hφ hG

end
end AbsoluteGrothendieck.CurveGroupIsomorphisms.GermsToIsomorphisms
