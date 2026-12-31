import AbelianVarieties.UniformBounds.RelativeStatements
import ZilberPink.SiegelEffective.UniformBounds.BlockDiagonal
import AbelianVarieties.UniformBounds.AndrePinkZannier.DomainDimension

theorem AndrePinkZannierTheory.P.dmn (l1 : SiegelZilberPink.L1) (l4 : SiegelZilberPink.L4) (l5 : SiegelZilberPink.L5) (l7 : SiegelZilberPink.L7) (l11 : SiegelZilberPink.SpecialDomainsAdmissible) : AndrePinkZannierTheory.SecondProjectionDimension := fun _ _ _ _ _ hs n hl =>
  AndrePinkZannierTheory.P.PairDomainDimension.main finSumFinEquiv l1 l4 l5 l7 l11 (fun _ => SiegelEffective.U.FibrePowerBlockStatement.mem_realSpan_iff_map_mem) hs n hl
