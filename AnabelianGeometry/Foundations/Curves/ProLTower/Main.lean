import Mathlib
import AnabelianGeometry.Foundations.Curves.ProLTower.Defs
import AnabelianGeometry.Foundations.Curves.ProLTower.ConstantClosure
import AnabelianGeometry.Foundations.Curves.ProLTower.PrimitiveElement
import AnabelianGeometry.Foundations.FieldTheory.TowerTransport.AlgebraicExtension
import AnabelianGeometry.Foundations.FieldTheory.Subfields.AlgebraicMonotone
import AnabelianGeometry.Foundations.Curves.HyperellipticInvolution.GenusAscent
import AnabelianGeometry.Foundations.FundamentalGroups.GenericTower.KummerStatement
import AnabelianGeometry.Foundations.FinitenessOfRationalPoints.FieldTransport.Places
import AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.BasicProperties
import AnabelianGeometry.Foundations.Curves.ProLTower.UniformizerAscent

noncomputable section

namespace PadicSections.G.Mv

open PadicSections.B

namespace TowerPairGenusExists

theorem genEx : NonHyperellipticDiagonalPair.GenEx := by
  intro k F _ _ _ hk hF
  have := hk
  exact (PadicSections.V.CBaseT_base k F hF).1

end TowerPairGenusExists

end PadicSections.G.Mv
