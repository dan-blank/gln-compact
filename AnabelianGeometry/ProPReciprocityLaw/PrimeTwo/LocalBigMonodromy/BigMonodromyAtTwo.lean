import AnabelianGeometry.ProPReciprocityLaw.PrimeTwo.LocalBigMonodromy.MatrixLieAlgebras
import AnabelianGeometry.ProPReciprocityLaw.PrimeTwo.LocalBigMonodromy.CartanClosedSubgroup
import AnabelianGeometry.ProPReciprocityLaw.PrimeTwo.LocalBigMonodromy.TorelliScalarOrBig
import AnabelianGeometry.ProPReciprocityLaw.PrimeTwo.LocalBigMonodromy.GaussPoint
import AnabelianGeometry.ProPReciprocityLaw.PrimeTwo.LocalBigMonodromy.BigMonodromyAtDeepLevels
import AnabelianGeometry.ProPReciprocityLaw.PrimeTwo.LocalBigMonodromy.GaloisLogarithm
import AnabelianGeometry.ProPReciprocityLaw.PrimeTwo.LocalBigMonodromy.SidonPencil
import AnabelianGeometry.ProPReciprocityLaw.PrimeTwo.LocalBigMonodromy.IwasawaAlgebraImage
import AnabelianGeometry.ProPReciprocityLaw.PrimeTwo.LocalBigMonodromy.HodgeTateEvaluation
import AnabelianGeometry.ProPReciprocityLaw.PrimeTwo.LocalBigMonodromy.ZerosOfGenericForm
import AnabelianGeometry.ProPReciprocityLaw.PrimeTwo.LocalBigMonodromy.Torelli


namespace MainClauses.AnabelianReciprocity.ProP.Two
open Filter Density Forms.Rigidity
open AnabelianReciprocityLaw.DeRham (AxSenTate)

attribute [local instance] Descent.Levels.compactSpace_openSubgroup

variable [RiemannExistence] {p g : ℕ} [Fact p.Prime] {P : Type} [Group P] [TopologicalSpace P] [IsTopologicalGroup P]
  [CompactSpace P] [TotallyDisconnectedSpace P]

theorem hasDichotomy (tate : AxSenTate p) {Y : Curve p (PadicAlgCl p) P} (deep : IsDeep Y g) (hg : 7 ≤ g) :
    HasDichotomy g Y := by
  have hP := deep.surface
  have hodge := hasHodgeTateDecomposition tate hP Y (by omega)
  obtain ⟨L⟩ := nonempty_leaf tate hP Y (gaussPointFieldExists tate)
    (hasSidonPencil (hg.trans (Y.genus_eq hP).ge) deep.not_hyperelliptic)
  refine ⟨deep, hodge, L, fun ψ hψ ne => ?_⟩
  have facts := L.iwasawaImageIsCompactMeasureRing hψ
  have frame := L.rationalFrameExists hP facts hψ ne
  have classes := L.classesExtend hP facts hψ ne
  have rows := L.exists_isHodgeTateEvaluationForm hψ facts
  exact (L.isScalar_or_isBig hψ facts frame classes rows hodge torusDichotomy).imp_left fun scalar =>
    ⟨isScalarAt hψ classes scalar, keepsFiltration tate (cartan p) hP hψ hodge facts frame classes
      (L.operatorsKeepFiltration hψ facts frame classes rows hodge) scalar⟩

theorem eventually_hasBigMonodromy (tate : AxSenTate 2) (Y : Curve 2 (PadicAlgCl 2) P) (hg : 2 ≤ g)
    (hP : IsProSurfaceGroup 2 g P) :
    ∀ᶠ V : OpenNormalSubgroup P in atBot, HasBigMonodromy (Y.restrict V.toOpenSubgroup) :=
  eventually_hasBigMonodromy_of (someMemberMoves tate hP Y (cartan 2) hg) <|
    (eventually_isDeep Y hg hP).mono fun _ ⟨g', deep⟩ =>
      ⟨g', hasDichotomy tate deep (by have := deep.six_le; have := deep.dvd; omega)⟩

end MainClauses.AnabelianReciprocity.ProP.Two
