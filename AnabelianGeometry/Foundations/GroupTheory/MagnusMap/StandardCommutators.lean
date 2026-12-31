import Mathlib
import AnabelianGeometry.Foundations.GroupTheory.TruncatedFreeAlgebra.DegreePiece
import AnabelianGeometry.Foundations.ProfiniteGroups.LowerCentralSeries.TorsionFreeStatement

attribute [local instance 100] LieRing.ofAssociativeRing

noncomputable section

open Classical
open scoped commutatorElement

namespace PadicSections
namespace G

variable {R : Type} [CommRing R] {X : Type}
