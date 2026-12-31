import AnabelianGeometry.GrothendieckTeichmuller.ProfiniteGroups.GroupLemmas.AbelianPart01
import AnabelianGeometry.GrothendieckTeichmuller.ProfiniteGroups.GroupLemmas.Part09
import AnabelianGeometry.GrothendieckTeichmuller.ProfiniteGroups.GroupLemmas.Part07
import AnabelianGeometry.GrothendieckTeichmuller.ProfiniteGroups.GroupLemmas.Part06
import AnabelianGeometry.GrothendieckTeichmuller.ProfiniteGroups.GroupLemmas.TwistPart01
import AnabelianGeometry.GrothendieckTeichmuller.ProfiniteGroups.GroupLemmas.Part12
import AnabelianGeometry.GrothendieckTeichmuller.ProfiniteGroups.GroupLemmas.Fixed
import AnabelianGeometry.GrothendieckTeichmuller.ProfiniteGroups.GroupLemmas.Part04
import AnabelianGeometry.GrothendieckTeichmuller.ProfiniteGroups.GroupLemmas.Part08
import AnabelianGeometry.GrothendieckTeichmuller.ProfiniteGroups.GroupLemmas.Part03
import AnabelianGeometry.GrothendieckTeichmuller.ProfiniteGroups.GroupLemmas.Part01
import AnabelianGeometry.GrothendieckTeichmuller.ProfiniteGroups.GroupLemmas.Part14
import AnabelianGeometry.GrothendieckTeichmuller.ProfiniteGroups.GroupLemmas.Outer

namespace PadicSections.GrothendieckTeichmullerTheory
open ModuliFrameLemmas

theorem PureBraidAssembly.all (H : PureBraidPremises) : ModuliFrameLemmas.All :=
  have hte := TwistTorusEmbedding.te H
  have hfxl := LastPointFixed.lastPointFixedGroup_of_base H (LastPointFixedBase.last_point_fixed_base H)
  have htw := MultitwistCentralizer.tw H hte hfxl
  have htl := CentraliserLifting.tl H htw
  have hfx := MultitwistFixedGroup.fx H hfxl htw
  have hdi := TwistDisjointness.di H htw
  have hab := WindingAbelianization.ab H
  have hcu := CuspTwistClosures.cu H hab hte hfxl htw htl hfx
  { fr := H.fr, sb := H.sb, on := H.on, wd := H.wd, ord := H.ord, tp := H.tp, sep := H.sep,
    ro := H.ro, arc := H.arc, ab := hab, te := hte, tw := htw, tl := htl, fx := hfx, di := hdi,
    nd := NodeKernel.nd H htw htl hfx hdi, cu := hcu, as := PointPushingConjugation.as H hte hfxl htw htl hcu,
    moduliFrame := ForgettingKernelMonotone.groupStatement_of_pureBraidPremises H hcu }

end PadicSections.GrothendieckTeichmullerTheory
