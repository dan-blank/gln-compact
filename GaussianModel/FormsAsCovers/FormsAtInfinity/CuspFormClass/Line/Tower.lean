import GaussianModel.FormsAsCovers.NearClass.ProductWithLine.Main
import GaussianModel.FormsAsCovers.NearClass.RealPlaces.LatticeTubes

namespace FormsAsCovers.Infinity.True

open GaussianFoundations.Laurent Filter Topology Grand.Limit FormsAsCovers.Graph Tests Tests.Cox Near Near.Arch
open Near.Copy (whole)
open Near.Line (stages eventually_stages)
open FormsAsCovers.Infinity.Norm (Setup)
open Grand (PolyFun)
open Grand.GradedComplexes (hilbert)
open RamanujanBound (BigLength)

noncomputable section

variable {K X P : Type} [OpField K] {d : ℕ}

variable (K d X) in
def towers [Divisors X] : Filter (Tower K d X) := countableGenerate ((fun u => {T | u ∈ T.space.Convex}) '' {u | IsConvex u})

instance [Divisors X] : CountableInterFilter (towers K X d) := inferInstanceAs (CountableInterFilter (countableGenerate _))

variable [Algebra ℚ K]

variable [NeZero d] [Divisors X]

end

end FormsAsCovers.Infinity.True
