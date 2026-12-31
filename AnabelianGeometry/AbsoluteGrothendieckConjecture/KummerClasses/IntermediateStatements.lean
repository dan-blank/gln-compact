import AnabelianGeometry.AbsoluteGrothendieckConjecture.KummerClasses.Defs
namespace AbsoluteGrothendieck.DegreeOnePrimeRigidity
open NumberField IsDedekindDomain NumberField.Set
noncomputable section

def Hat.map {k K : Type} [Field k] [Field K] (f : kˣ →* Kˣ) (x : Hat k) : Hat K :=
  ⟨fun M => f (x.1 M), fun M N h => by
    obtain ⟨z, hz⟩ := x.2 M N h
    exact ⟨f z, by simp only [hz, map_mul, map_pow]⟩⟩
end
end AbsoluteGrothendieck.DegreeOnePrimeRigidity
