import Mathlib

namespace PadicSections
namespace G
namespace CharpolyRevLogDerivative

open PowerSeries

noncomputable def geo {R J : Type} [CommRing R] [Fintype J] [DecidableEq J] (M : Matrix J J R) :
    Matrix J J (PowerSeries R) := fun i j => PowerSeries.mk fun n => (M ^ n) i j

end CharpolyRevLogDerivative
end G
end PadicSections
