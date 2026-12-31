import AnabelianGeometry.AbsoluteGrothendieckConjecture.MarkedLineExtensions.AbelianCoverDefs

namespace AbsoluteGrothendieck.LocalLinesDensityOne
open NumberField IsDedekindDomain AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.ConfigurationProductFibres AbsoluteGrothendieck.DegreeOnePrimeRigidity AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.L0 AbsoluteGrothendieck.L1
  AbsoluteGrothendieck.CrossedProductTowers AbsoluteGrothendieck.ClassGroupPTorsion AbsoluteGrothendieck.ProPCurveIsomorphisms
open scoped IntermediateField
noncomputable section

variable (p : ℕ) [Fact p.Prime]

def LineGroupFromField : Prop := ∀ (k : Type) [Field k] [NumberField k] (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
    [CompactSpace E] [T2Space E] [TotallyDisconnectedSpace E] (pr : E →* AbsGaloisGroup₂ k) (m : ℕ)
    (x : Fin (m + 3) → E) [Algebra k ℚ_[p]] (ι : Kb k →+* Qb p) (N : Subgroup E) [N.Normal]
    (KK : Type) [Field KK] [Algebra (Qb p) KK] (ac : Gam pr p ι →* RingAut KK) (t : KK) (y : Fin (m + 2) → ℚ_[p]),
    Mark pr x → N ≤ pr.ker →
    (∀ c : k, ι (algebraMap k (Kb k) c) = algebraMap ℚ_[p] (Qb p) (algebraMap k ℚ_[p] c)) →
    Function.Surjective (prG pr p ι) → IsGaloisFieldOverLine pr x p ι N ac t y →
    ∃ (Ω : Type) (_ : Field Ω) (_ : Algebra ℚ_[p] Ω) (_ : Algebra (RatFunc ℚ_[p]) Ω)
      (_ : IsScalarTower ℚ_[p] (RatFunc ℚ_[p]) Ω) (_ : IsAlgClosure (RatFunc ℚ_[p]) Ω) (ι' : Kb k →+* Ω)
      (π : (Ω ≃ₐ[RatFunc ℚ_[p]] Ω) →* E ⧸ N), L0d pr x ℚ_[p] y ι' N π ∧
      ∀ (ε : ℕ+ → Kb k) (M : ℕ+), KilledByCharacters pr N M → HasRegularEigenforms pr ε x p ι ac t M → Frm pr ε x ℚ_[p] ι' N π M
end
end AbsoluteGrothendieck.LocalLinesDensityOne
