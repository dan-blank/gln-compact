import AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.FreeCover.Notation

section

namespace AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Up.W71.ExistenceParts
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights
  AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.ClosedSurfaceClasses.Up.L0
noncomputable section
variable (p : ℕ) [Fact p.Prime]

def CleanPairModule : Prop := ∀ (X : Ctx p) (V : Subgroup X.F) (d e R : ℕ) (b : Fin R → V) (act : OpenInertiaAction p (d + 1 + e))
    (ab : X.F → Fin (d + 1 + e) → ℤ_[p]) (c : Fin (d + 1) → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p]))
    (up : Fin e → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p])), IsOpen (V : Set X.F) → IsFreeProPBasis p V R b →
    Rad X.x ≤ V → (∀ y ∈ Rad X.x, ab y = 0) → Pair p X.ρ V act ab → openActionHodgeTateData p d e act c up → ∃ D T lam, IsMod X V d e R b ab D T lam
def Dim_Cut : Prop := ∀ (X : Ctx p) (M : Mod X), ∃ c : Fin (M.d + 1) → Fin M.h → ℂ_[p],
    (∀ j, M.MarkedFormHasWeight₂ 1 (c j)) ∧ LinearIndependent ℂ_[p] c ∧
    (∀ c' : Fin M.h → ℂ_[p], M.MarkedFormHasWeight₂ 1 c' → c' ∈ Submodule.span ℂ_[p] (Set.range c)) ∧
    ∀ a : M.B, (∀ j, form (c j) a = 0) → a = 0
end
end AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Up.W71.ExistenceParts
end

section

namespace AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Up.TransportRankOne
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.GaussFields.LogDerivativeLimits AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights
  AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.FreeProPHodgeTateWeights.B AbsoluteGrothendieck.SenOperatorDepthTwo.E AbsoluteGrothendieck.ClosedSurfaceClasses.Up.L0 Filter Topology
noncomputable section
variable (p : ℕ) [Fact p.Prime]

def Data {X : Ctx p} (M : Mod X) (act : OpenInertiaAction p M.h) (c : Fin (M.d + 1) → (padicRationalSpace p M.h →+ ℂ_[p]))
    (up : Fin M.e → (padicRationalSpace p M.h →+ ℂ_[p]))
    (U : padicInertiaSubgroup p → Matrix (Fin M.R) (Fin M.R) (padicIntMvPowerSeries p M.h)) : Prop :=
  Pair p X.ρ M.V act M.ab ∧ IsFoxDerivationMatrix (R := M.R) (m := 0) p X.ρ M.V M.V act M.ab M.b Fin.elim0 M.D U ∧
    ClosedSurfaceClasses.IsFreeSenModuleWithJetCondition p M.d M.e M.R act c up U M.T (fun r => M.ab (M.b r)) (M.D '' (Rad X.x : Set X.F)) M.lam
def del {X : Ctx p} (M : Mod X) : Fin M.R → M.B := fun r => M.ab (M.b r)

def TransportedAction : Prop := ∀ (X X1 : Ctx p) (M : Mod X) (M1 : Mod X1) (y : Sym M M1) act c up U act1 c1 up1 U1,
    Data p M act c up U → Data p M1 act1 c1 up1 U1 →
    (∀ v ∈ M.V, dZ p (del p M) (M.D v) = th p (M.ab v) - 1) ∧
    (∀ Ψ Ψ' : Matrix (Fin M1.R) (Fin M.R) (padicIntMvPowerSeries p M1.h),
      (∀ v ∈ M.V, Ψ.mulVec (fun r => psh p (latticeMapMatrix₂ p y.q) (M.D v r)) = Ψ'.mulVec fun r => psh p (latticeMapMatrix₂ p y.q) (M.D v r)) →
      Ψ = Ψ') ∧
    ∃ (Φ : Matrix (Fin M1.R) (Fin M.R) (padicIntMvPowerSeries p M1.h)) (Φ' : Matrix (Fin M.R) (Fin M1.R) (padicIntMvPowerSeries p M1.h))
      (U' : padicInertiaSubgroup p → Matrix (Fin M.R) (Fin M.R) (padicIntMvPowerSeries p M.h))
      (T' : Matrix (Fin M.R) (Fin M.R) (padicComplexPowerSeries p M.h)) (H : Subgroup (padicInertiaSubgroup p)),
      Φ * Φ' = 1 ∧ Φ' * Φ = 1 ∧
      (∀ v ∈ M.V, M1.D (y.φ v) = Φ.mulVec fun r => psh p (latticeMapMatrix₂ p y.q) (M.D v r)) ∧
      (∀ r, ∑ r1, Φ r1 r * (th p (del p M1 r1) - 1) = psh p (latticeMapMatrix₂ p y.q) (th p (del p M r) - 1)) ∧
      ClosedSurfaceClasses.IsFreeSenModule p M.d M.e M.R act c up U' T' ∧ IsOpen (H : Set (padicInertiaSubgroup p)) ∧
      (∀ σ ∈ H, ∀ m, dZ p (del p M) (auxiliaryActionDatum p act U σ m) = openActionSubst p act σ (dZ p (del p M) m)) ∧
      (∀ σ ∈ H, ∀ m, dZ p (del p M) m = 0 → auxiliaryActionDatum p act U' σ m = th p (M.ab (y.u σ)) • auxiliaryActionDatum p act U σ m) ∧
      ∀ t1 u1, isLogHodgeTateDecomposition p M1.d M1.e c1 up1 t1 u1 →
        (Φ.map (iA p)).map (senDerivation₂ p M1.d M1.e c1 t1) + M1.T * Φ.map (iA p) =
          Φ.map (iA p) * T'.map (twistedSubstitutionCp p y.σ (latticeMapMatrix₂ p y.q))

def TransportedActionReduction : Prop := galoisDataGivesSenOperator → SenCommutesTwistedEquivariantMap p → TransportedAction p
end
end AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Up.TransportRankOne
end

section

namespace AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Up.PointsSpecialisationsForms
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights
  AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.ClosedSurfaceClasses.Up.L0 Filter Topology Matrix
noncomputable section
variable (p : ℕ) [Fact p.Prime]

structure InC : Prop where
  ex : MarkedGroupDataExist₂ p
  hy : EtaExistsUnique p
  hyn : EtaEmbeddingNaturality p
  fld : EtaBoundByIndex p
  fn : FunAuxiliaryStatement p
  ind : IndependenceStatement p
  ons : RestrictionToSigmaRingHom p
  cl1 : ClassesOfPoint p

variable {p}
variable (p)

variable {p}
variable (p)

end
end AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Up.PointsSpecialisationsForms
end
