import Motives.Shtukas.AbelianVarieties.Statement.Hypotheses
import Motives.AbelianVarieties.Shtukas.Abelian.Curves.Main
import Motives.AbelianVarieties.Shtukas.Abelian.Vectors.Traces
import Motives.AbelianVarieties.Shtukas.Abelian.FixedLattice.Main
import Motives.AbelianVarieties.Shtukas.Abelian.Order.Main
import Motives.AbelianVarieties.Shtukas.Abelian.Twist.Main

namespace ShtukaTheory.Abelian

structure Works [ElementFunctorNoiseTheory] (W : HeightedPlaceSystem) : Prop where
  shtukas : W.HasShtukas
  speed : W.HasSpeed
  theta : Theta.Theorem W
  corollary : Theta.Corollary W
  gluing : Gluing.Theorem W
  entries : Gluing.Entries W

end ShtukaTheory.Abelian
