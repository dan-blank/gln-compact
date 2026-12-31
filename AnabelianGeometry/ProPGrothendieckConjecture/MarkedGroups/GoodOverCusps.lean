import AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.Main
import ForMathlib.Compatibility.MemLp

open AbsoluteGrothendieck

namespace ProPGrothendieck.D.L0
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights
  AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup Filter Topology
open AbsoluteGrothendieck.L0 hiding Good Ctx Arith IsMod Mod Pt Step Sym Tr
noncomputable section
variable (p : ℕ) [Fact p.Prime]

export _root_.AbsoluteGrothendieck.ClosedSurfaceGroupGalois.Up.L0 (Rad Good)

def IsFreeMarkedGroup (H0 : Subgroup (padicInertiaSubgroup p)) (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F]
    (ρ : H0 →* MulAut F) {g n : ℕ} (α β : Fin g → F) (x : Fin n → F) : Prop :=
  (p ≠ 2 ∧ IsOpen (H0 : Set (padicInertiaSubgroup p)) ∧ ProP p F ∧ IsFreeProP p (⊤ : Subgroup F) ∧ isJointlyContinuousAction p H0 F ρ ∧ 2 ≤ g) ∧
    (∀ (V : Subgroup F) (R : ℕ) (b : Fin R → V), IsOpen (V : Set F) → IsFreeProPBasis p V R b → 2 ≤ R) ∧ α = β ∧ Rad x = ⊥

structure Ctx where
  H0 : Subgroup (padicInertiaSubgroup p)
  F : Type
  [iG : Group F]
  [iT : TopologicalSpace F]
  [iTG : IsTopologicalGroup F]
  [iC : CompactSpace F]
  [iH : T2Space F]
  [iD : TotallyDisconnectedSpace F]
  ρ : H0 →* MulAut F
  g : ℕ
  n : ℕ
  α : Fin g → F
  β : Fin g → F
  x : Fin n → F
  hyp : IsFreeMarkedGroup p H0 F ρ α β x
  good : Good p ρ (Rad x)

attribute [instance] Ctx.iG Ctx.iT Ctx.iTG Ctx.iC Ctx.iH Ctx.iD

variable {p}

def IsMod (X : Ctx p) (V : Subgroup X.F) (d e R : ℕ) (b : Fin R → V) (ab : X.F → Fin (d + 1 + e) → ℤ_[p])
    (D : X.F → Fin R → padicIntMvPowerSeries p (d + 1 + e)) (T : Matrix (Fin R) (Fin R) (padicComplexPowerSeries p (d + 1 + e))) : Prop :=
  IsOpen (V : Set X.F) ∧ IsFreeProPBasis p V R b ∧
  ∃ (act : OpenInertiaAction p (d + 1 + e)) (c : Fin (d + 1) → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p]))
    (up : Fin e → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p]))
    (U : padicInertiaSubgroup p → Matrix (Fin R) (Fin R) (padicIntMvPowerSeries p (d + 1 + e))),
    Pair p X.ρ V act ab ∧ IsFoxDerivationMatrix (R := R) (m := 0) p X.ρ V V act ab b Fin.elim0 D U ∧ Bare p d e R act c up U T

structure Mod (X : Ctx p) where
  V : Subgroup X.F
  d : ℕ
  e : ℕ
  R : ℕ
  b : Fin R → V
  ab : X.F → Fin (d + 1 + e) → ℤ_[p]
  D : X.F → Fin R → padicIntMvPowerSeries p (d + 1 + e)
  T : Matrix (Fin R) (Fin R) (padicComplexPowerSeries p (d + 1 + e))
  ex : IsMod X V d e R b ab D T
  cap : Rad X.x ≤ V ∧ ∀ y ∈ Rad X.x, ab y = 0

namespace Mod
variable {X : Ctx p} (M : Mod X)
abbrev h : ℕ := M.d + 1 + M.e
abbrev B : Type := Fin M.h → ℤ_[p]
def FormHasWeight₃ (k : ℤ) (c : Fin M.h → ℂ_[p]) : Prop := (fun v : M.V => form c (M.ab v)) ∈ HomsOfWeight₂ p X.ρ M.V k
end Mod

structure Pt {X : Ctx p} (M : Mod X) where
  c : Fin (M.d + 1) → Fin M.h → ℂ_[p]
  c_wt : ∀ j, M.FormHasWeight₃ 1 (c j)
  c_ind : LinearIndependent ℂ_[p] c
  G : GaussField₂ p (M.d + 1)

namespace Pt
variable {X : Ctx p} {M : Mod X} (z : Pt M)
def β (a : M.B) : z.G.CC := ∑ j, z.G.θ j * z.G.io (form (z.c j) a)
def T : Matrix (Fin M.R) (Fin M.R) (PowerSeries z.G.CC) := M.T.map (onS z.G.io z.β)
def K (x : z.G.CC) : Submodule z.G.CC (Fin M.R → PowerSeries z.G.CC) := KK z.β z.T (fun r => M.ab (M.b r)) x
def m (x : z.G.CC) : ℕ := Module.finrank z.G.CC (z.K x)
def P (x : z.G.CC) : z.G.De → M.B := z.G.PP z.β x
def eta (x : z.G.CC) : Fin M.h → Fin (M.d + 1) → z.G.CC := z.G.hy (z.P x)
def E (x : z.G.CC) (j k : Fin (M.d + 1)) : z.G.CC := z.G.frm (z.c j) fun i => z.eta x i k
end Pt
end
end ProPGrothendieck.D.L0


namespace ProPGrothendieck.D.L0
export _root_.AbsoluteGrothendieck.L0 (Bare Conv)
export _root_.AbsoluteGrothendieck.L0 (GaussField₂ KK Rat)
export _root_.AbsoluteGrothendieck.L0 (Rep Spec Split)
export _root_.AbsoluteGrothendieck.L0 (dd eps es form onS)
export _root_.AbsoluteGrothendieck.L0 (shift val)
end ProPGrothendieck.D.L0
namespace ProPGrothendieck.D.L0.GF
export _root_.AbsoluteGrothendieck.L0.GaussField₂ (C' CC De FF FF_eq PP dense)
export _root_.AbsoluteGrothendieck.L0.GaussField₂ (ext frm gauss hy io mk norm_p rt zp)
export _root_.AbsoluteGrothendieck.L0.GaussField₂ (zp_cont θ κ)
end ProPGrothendieck.D.L0.GF
namespace ProPGrothendieck.D.W71
end ProPGrothendieck.D.W71
namespace ProPGrothendieck.D.W71.Ch
export _root_.AbsoluteGrothendieck.W71.Ch (holomorphicClosureProperties)
end ProPGrothendieck.D.W71.Ch
namespace ProPGrothendieck.D.W71.Ch.MarkedGroupLemmasThree
export _root_.AbsoluteGrothendieck.W71.Ch.holomorphicClosureProperties (add mk neg zero)
end ProPGrothendieck.D.W71.Ch.MarkedGroupLemmasThree
namespace ProPGrothendieck.D.W71.Fn
end ProPGrothendieck.D.W71.Fn
namespace ProPGrothendieck.D.W71.Fn.fn_Set
export _root_.AbsoluteGrothendieck.W71.Fn.fn_Set (hL hr hβ mk)
end ProPGrothendieck.D.W71.Fn.fn_Set
namespace ProPGrothendieck.D.W72
export _root_.AbsoluteGrothendieck.W72 (Bd)
export _root_.AbsoluteGrothendieck.W72 (Lin Sys Tate)
end ProPGrothendieck.D.W72
namespace ProPGrothendieck.D.W72.Cmp
end ProPGrothendieck.D.W72.Cmp
namespace ProPGrothendieck.D.W72.Core
end ProPGrothendieck.D.W72.Core
namespace ProPGrothendieck.D.W72.Eta
end ProPGrothendieck.D.W72.Eta
namespace ProPGrothendieck.D.W72.Fox
end ProPGrothendieck.D.W72.Fox
namespace ProPGrothendieck.D.W72.Iso
end ProPGrothendieck.D.W72.Iso
namespace ProPGrothendieck.D.W72.Mult
end ProPGrothendieck.D.W72.Mult
namespace ProPGrothendieck.D.W72.Sex.actionClosedPredicate
export _root_.AbsoluteGrothendieck.W72.Sex.actionClosedPredicate (P act add mk neg sub zero)
end ProPGrothendieck.D.W72.Sex.actionClosedPredicate
namespace ProPGrothendieck.D.W72.Step
end ProPGrothendieck.D.W72.Step
namespace ProPGrothendieck.D.W72.U
end ProPGrothendieck.D.W72.U
namespace ProPGrothendieck.D.ConstantClassPlane
export _root_.AbsoluteGrothendieck.ConstantClassPlane (ex g1 g2)
end ProPGrothendieck.D.ConstantClassPlane
namespace ProPGrothendieck.D.ConstantClassPlane.Latn.LaH
export _root_.AbsoluteGrothendieck.ConstantClassPlane.AlmostOrthonormalBasisLattice.NormedLatticeData (mk smul)
end ProPGrothendieck.D.ConstantClassPlane.Latn.LaH
namespace ProPGrothendieck.D.ConstantClassPlane.Line.multUltrametricNorm
export _root_.AbsoluteGrothendieck.ConstantClassPlane.Line.multUltrametricNorm (add mk mul one pos zero)
end ProPGrothendieck.D.ConstantClassPlane.Line.multUltrametricNorm
namespace ProPGrothendieck.D.ConstantClassPlane.MarkedGroupLemmasTwelve
export _root_.AbsoluteGrothendieck.ConstantClassPlane.PB (A De F K Norm a2 act ga io)
export _root_.AbsoluteGrothendieck.ConstantClassPlane.PB (mk norm_p r Γ β γ ρ χ)
end ProPGrothendieck.D.ConstantClassPlane.MarkedGroupLemmasTwelve
namespace ProPGrothendieck.D.ConstantClassPlane.MarkedGroupLemmasThirteen
export _root_.AbsoluteGrothendieck.ConstantClassPlane.PlaneClassData (D1 T U d jets m mk w0 x δ κ)
end ProPGrothendieck.D.ConstantClassPlane.MarkedGroupLemmasThirteen
namespace ProPGrothendieck.D.TransportRankOne
export _root_.AbsoluteGrothendieck.TransportRankOne (res)
end ProPGrothendieck.D.TransportRankOne
namespace ProPGrothendieck.D.TransportRankOne.Cof.MarkedGroupLemmasFourteen
export _root_.AbsoluteGrothendieck.TransportRankOne.Cof.cf_H (ext ext_iff mk x y z)
end ProPGrothendieck.D.TransportRankOne.Cof.MarkedGroupLemmasFourteen
namespace ProPGrothendieck.D.TransportRankOne.Res
end ProPGrothendieck.D.TransportRankOne.Res
namespace ProPGrothendieck.D.TransportRankOne.S0
end ProPGrothendieck.D.TransportRankOne.S0
namespace ProPGrothendieck.D.TransportRankOne.MarkedGroupLemmasFifteen.MarkedGroupLemmasSixteen
export _root_.AbsoluteGrothendieck.TransportRankOne.EigensectionSubspace.holomorphicClosureProperties₂ (C X add es mk mono mul)
end ProPGrothendieck.D.TransportRankOne.MarkedGroupLemmasFifteen.MarkedGroupLemmasSixteen
namespace ProPGrothendieck.D.TransportRankOne.MarkedGroupLemmasFifteen.MarkedGroupLemmasSeventeen
export _root_.AbsoluteGrothendieck.TransportRankOne.EigensectionSubspace.torsionValueProperties (C X add mk mul)
end ProPGrothendieck.D.TransportRankOne.MarkedGroupLemmasFifteen.MarkedGroupLemmasSeventeen
namespace ProPGrothendieck.D.TransportRankOne.Te
end ProPGrothendieck.D.TransportRankOne.Te
namespace ProPGrothendieck.D.TransportRankOne.Tra
end ProPGrothendieck.D.TransportRankOne.Tra
namespace ProPGrothendieck.D.PointsSpecialisationsForms
export _root_.AbsoluteGrothendieck.PointsSpecialisationsForms (GaussFieldCocycleHypotheses)
end ProPGrothendieck.D.PointsSpecialisationsForms
namespace ProPGrothendieck.D.PointsSpecialisationsForms.InG
export _root_.AbsoluteGrothendieck.PointsSpecialisationsForms.GaussFieldCocycleHypotheses (d det eta ev ext int)
export _root_.AbsoluteGrothendieck.PointsSpecialisationsForms.GaussFieldCocycleHypotheses (mk nat pc res supp sw wc)
end ProPGrothendieck.D.PointsSpecialisationsForms.InG
namespace ProPGrothendieck.D.PointsSpecialisationsForms.Pl
end ProPGrothendieck.D.PointsSpecialisationsForms.Pl
namespace ProPGrothendieck.D.PointsSpecialisationsForms.X2
end ProPGrothendieck.D.PointsSpecialisationsForms.X2
