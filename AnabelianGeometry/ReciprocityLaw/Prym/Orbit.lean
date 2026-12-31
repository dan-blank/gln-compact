import AnabelianGeometry.ReciprocityLaw.Prym.OrbitBall
import AnabelianGeometry.ReciprocityLaw.Prym.OrbitJoin
import AnabelianGeometry.ReciprocityLaw.Prym.OrbitTame
import AnabelianGeometry.ReciprocityLaw.Prym.OrbitTwist


namespace MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Prym

theorem oneOrbit : OneOrbit := Orbit.oneOrbit_of Orbit.ballOfCircle Orbit.goodForms Orbit.twisting

end MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Prym
