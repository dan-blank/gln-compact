module

public import AbcConjecture.Foundations.Heights.Transfer.Place
import AbcConjecture.Foundations.Heights.PlaceIncrements.OneIndex
public import AbcConjecture.Foundations.Heights.Transfer.Reduction
public import AbcConjecture.Foundations.Heights.Variables.MostPrimes
public import AbcConjecture.Foundations.Heights.ShearDivision.Residues
import AbcConjecture.Foundations.Heights.ZetaClasses.OnePrime
public import AbcConjecture.Foundations.Heights.RealPlace.IsometricEmbedding
public import AbcConjecture.Foundations.WittJets.LiouvillePoints.OrderClasses

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace AbcFoundations.Heights
open HCone

namespace Setup
variable {R : Regime} (S : Setup R)

theorem exists_ultra : ∃ (N : Type) (_ : RkLat N), Nonempty (RkLat.IsUltra R.U (fun _ => S.A.M.Sub Unit) N) :=
  RkLat.exists_ultra R.U _ 1 fun _ => S.A.mass.le

def SubobjectUltraproduct : Type := S.exists_ultra.choose

instance : RkLat S.SubobjectUltraproduct := S.exists_ultra.choose_spec.choose

end Setup

end AbcFoundations.Heights
