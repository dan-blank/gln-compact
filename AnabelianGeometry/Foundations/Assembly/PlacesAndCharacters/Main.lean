import Mathlib
import AnabelianGeometry.Foundations.Assembly.PlacesAndCharacters.Part01
import AnabelianGeometry.Foundations.Curves.ChebotarevOnLine.Main
import AnabelianGeometry.Foundations.Assembly.PlacesAndCharacters.Part02

namespace PadicSections
namespace G

theorem blockM_holds : BlockM :=
  blockM_of_cheb ChebotarevTwoPointsProof.chebotarevTwoPoints_holds

end G
end PadicSections
