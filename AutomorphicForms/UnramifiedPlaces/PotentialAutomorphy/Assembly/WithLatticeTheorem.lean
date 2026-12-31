import AutomorphicForms.UnramifiedPlaces.PotentialAutomorphy.Assembly.FromLatticeTheorem
import AutomorphicForms.UnramifiedPlaces.PotentialAutomorphy.BasedRings.WeylFormulas

namespace UnramifiedPlaces
open GeneralLinearForms

theorem potential_of_rigid (rig : PotentialAutomorphy.Rigid) (t : AdelicTransferComparison.Transfers) : Descent.Potential := PotentialAutomorphy.potential PotentialAutomorphy.lattice rig t

end UnramifiedPlaces
